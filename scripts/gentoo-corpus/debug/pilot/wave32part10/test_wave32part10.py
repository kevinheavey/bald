"""Offline recipe checks and optional pinned corpus integration."""

import argparse
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

import extract10
import review_notices


class Attribution10(unittest.TestCase):
    def test_member_pin(self):
        with tarfile.open(fileobj=io.BytesIO(), mode="w") as archive:
            with self.assertRaisesRegex(ValueError, "member mismatch"):
                extract10.inventory(archive, {"root": "x", "members_sha256": "0" * 64})

    def test_missing_markers(self):
        names = ["a.c", "b.h", "c.cpp", "README"]
        selected = {"a.c": b"Copyright (C) 2000", "b.h": b"public domain"}
        self.assertEqual(extract10.gaps(names, selected), {
            "a.c": ["terms"], "b.h": ["attribution"], "c.cpp": ["attribution", "terms"],
        })

    @unittest.skipUnless(os.getenv("ATTR10_CACHE"), "set ATTR10_CACHE")
    def test_release(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            extract10.build(Path(os.environ["ATTR10_CACHE"]), out)
            raw = (out / "evidence.json").read_bytes()
            self.assertEqual(extract10.sha(raw),
                             "458cd62687214ee86ba91802da77da1922f176bbd3ee7bf20cc917fd35de8470")
            evidence = json.loads(raw)
            owners = evidence["owners"]
            self.assertEqual(len(owners), 9)
            self.assertEqual(sum(len(o["upstream"]) for o in owners.values()), 189)
            omni = owners["net-misc/omnisync-1.0_p20200130-r1"]
            excerpts = [(out / "sources" / r["path"]).read_bytes() for r in omni["upstream"]]
            self.assertEqual(sum(b"OpenSSL library" in b for b in excerpts), 2)
            self.assertTrue(any(b"All advertising materials" in b for b in excerpts))
            recipes = [
                {"cpv": cpv, "effective": {"LICENSE": info["license"]}}
                for cpv, info in owners.items()
            ]
            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            (root / "input").write_text(json.dumps({"owners": owners, "packages": {}}))
            draft = review_notices.review(argparse.Namespace(
                recipes=root / "recipes", base_recipes=root / "base",
                evidence=root / "input", public_part=None, sources=out / "sources",
                captures=root, out=root / "stage",
            ))
            self.assertCountEqual(draft["issues"], [
                f"{cpv}: {issue}" for cpv in owners
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            self.assertTrue(draft["review_required"])
            self.assertEqual(len(draft["files"]), 12)
            for owner in draft["owners"].values():
                self.assertFalse(owner["redistributable"])


if __name__ == "__main__":
    unittest.main()
