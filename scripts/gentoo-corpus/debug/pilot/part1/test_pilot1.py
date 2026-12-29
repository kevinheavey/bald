"""Exercise all six real inputs. See README for optional offline and reviewer paths."""

import json
import os
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

import extract


class Pilot1(unittest.TestCase):
    def test_bad_index(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "SHA256SUMS").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                extract.prepare(root / "out", root)

    def test_sources(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            out = root / "evidence"
            mirror = os.getenv("PILOT1_MIRROR")
            evidence = extract.prepare(out, Path(mirror) if mirror else None)
            path = out / "owners.json"
            self.assertEqual(
                extract.sha(path.read_bytes()),
                "aff4c19bbf3aec3f6325e508cdf2ca87a766d577c503ac0cea44fa2ab90a3b8e",
            )
            self.assertEqual(evidence["packages"], {})
            self.assertEqual(len(evidence["owners"]), 6)
            for owner in evidence["owners"].values():
                for item in owner["upstream"] + list(owner["texts"].values()):
                    data = (out / "sources" / item["path"]).read_bytes()
                    self.assertEqual(extract.sha(data), item["sha256"])
            if os.getenv("PILOT1_REVIEW"):
                self.check_review(root, path, evidence["owners"])

    def check_review(self, root, path, owners):
        import review_notices

        recipes = [
            {"cpv": cpv, "effective": {"LICENSE": owner["license"]}}
            for cpv, owner in owners.items()
        ]
        (root / "recipes").write_text(json.dumps(recipes))
        (root / "base").write_text("[]")
        result = review_notices.review(
            Namespace(
                recipes=root / "recipes",
                base_recipes=root / "base",
                captures=root / "empty",
                sources=path.parent / "sources",
                evidence=path,
                public_part=None,
                out=root / "draft",
            )
        )
        self.assertCountEqual(
            result["issues"],
            [f"{cpv}: {issue}" for cpv in owners
             for issue in ("no selected records", "unknown RESTRICT")],
        )
        self.assertTrue(result["review_required"])
        for cpv in owners:
            self.assertFalse(result["owners"][cpv]["redistributable"])
            self.assertIn(f"notices/{cpv.replace('/', '__')}.txt", result["files"])


if __name__ == "__main__":
    unittest.main()
