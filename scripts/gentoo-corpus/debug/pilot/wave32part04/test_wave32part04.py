"""Run directly. Set WAVE32PART04_CACHE for the pinned integration test."""

import argparse
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

import extract04

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices


class Attribution04(unittest.TestCase):
    def test_inventory(self):
        data = b"notice\r\nbody\n"
        target = {
            "root": "pkg", "members": ["a.c:1-1"],
            "inventory_sha256": extract04.sha(f"{extract04.sha(data)}  a.c\n".encode()),
        }
        for case in ("ok", "duplicate", "changed body", "link", "missing"):
            with self.subTest(case=case):
                buf = io.BytesIO()
                with tarfile.open(fileobj=buf, mode="w") as tar:
                    if case != "missing":
                        item = tarfile.TarInfo("pkg/a.c")
                        raw = data.replace(b"body", b"edit") if case == "changed body" else data
                        if case == "link":
                            item.type = tarfile.SYMTYPE
                            raw = b""
                        item.size = len(raw)
                        tar.addfile(item, io.BytesIO(raw))
                        if case == "duplicate":
                            tar.addfile(item, io.BytesIO(raw))
                buf.seek(0)
                with tarfile.open(fileobj=buf) as tar:
                    if case != "ok":
                        with self.assertRaises(ValueError):
                            extract04.inventory(tar, target)
                        continue
                    extract04.inventory(tar, target)
                    self.assertEqual(extract04.excerpt(tar, "pkg", "a.c:1-1")[1], b"notice\r\n")
                    with self.assertRaises(ValueError):
                        extract04.excerpt(tar, "pkg", "a.c:1-3")

    def test_bad_index(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                extract04.build(root, root / "out")
            self.assertFalse((root / "out").exists())

    @unittest.skipUnless(os.getenv("WAVE32PART04_CACHE"), "set WAVE32PART04_CACHE")
    def test_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "private"
            extract04.build(Path(os.environ["WAVE32PART04_CACHE"]), out)
            evidence = out / "evidence.json"
            self.assertEqual(extract04.sha(evidence.read_bytes()),
                             "639c1e0e982fb33daba0e7645ce1512d8df9e4b33d45c556685c4ce9629ec346")
            data = json.loads(evidence.read_bytes())
            self.assertEqual(data["packages"], {})
            owners = data["owners"]
            self.assertEqual(len(owners), 9)
            self.assertIn("wav.c", data["archives"]["net-misc/liveice-2000530-r3"]["no_terms_marker_in_excerpt"])
            recipes = [{"cpv": cpv, "effective": {"LICENSE": owner["license"]}}
                       for cpv, owner in owners.items()]
            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            draft = review_notices.review(argparse.Namespace(
                recipes=root / "recipes", base_recipes=root / "base", evidence=evidence,
                public_part=None, sources=out / "sources", captures=root, out=root / "stage",
            ))
            self.assertCountEqual(draft["issues"], [
                f"{cpv}: {issue}" for cpv in owners
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            self.assertTrue(draft["review_required"])
            for owner in draft["owners"].values():
                self.assertFalse(owner["redistributable"])
            notices = root / "stage" / "notices"
            for cpv, phrase, count in [
                ("net-ftp/vsftpd-3.0.5-r2", b"linked against the OpenSSL libraries", 2),
                ("net-mail/isync-1.5.1", b"only incompatibility are advertising clauses", 1),
                ("net-mail/isync-1.5.1", b"GPL-2.0-or-later WITH LicenseRef-isync-GPL-exception", 23),
                ("net-misc/bopm-3.1.3-r7", b"As a special exception", 2),
                ("net-misc/bopm-3.1.3-r7", b"INTERNET SOFTWARE CONSORTIUM DISCLAIMS", 2),
                ("media-sound/gom-0.29.103-r1", b"Copyright by Hannu Savolainen", 1),
                ("mail-filter/bogofilter-1.2.5-r1", b"copyright 2001 Simon Tatham", 1),
            ]:
                with self.subTest(cpv=cpv, phrase=phrase):
                    content = (notices / (cpv.replace("/", "__") + ".txt")).read_bytes()
                    self.assertEqual(content.count(phrase), count)


if __name__ == "__main__":
    unittest.main()
