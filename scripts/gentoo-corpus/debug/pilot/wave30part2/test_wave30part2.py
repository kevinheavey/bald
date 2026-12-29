"""Exercise member handling and the offline wave 30 notice handoff."""

import argparse
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

import extract_wave30part2 as wave

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices


class Wave30Part2(unittest.TestCase):
    def select(self, spec, types=(tarfile.REGTYPE,)):
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as archive:
            for kind in types:
                item = tarfile.TarInfo("root/test")
                item.type = kind
                data = b"a\r\nb\n" if item.isfile() else b""
                item.size = len(data)
                archive.addfile(item, io.BytesIO(data))
        buf.seek(0)
        with tarfile.open(fileobj=buf) as archive:
            return list(wave.selections(archive, {"root": "root", "members": [spec]}))

    def test_member_bytes(self):
        (_, data, origin), = self.select("test:1-1")
        self.assertEqual(data, b"a\r\n")
        self.assertEqual(origin["member_sha256"], wave.pilot.sha(b"a\r\nb\n"))

    def test_bad_selection(self):
        for spec, kinds in [
            ("test", [tarfile.SYMTYPE]), ("test", [tarfile.LNKTYPE]),
            ("test", [tarfile.REGTYPE] * 2), ("test:1-3", [tarfile.REGTYPE]),
            ("missing", [tarfile.REGTYPE]),
        ]:
            with self.subTest(spec=spec, kinds=kinds), self.assertRaises(ValueError):
                self.select(spec, kinds)

    def test_bad_pin(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                wave.build(root, root / "out")

    @unittest.skipUnless(os.getenv("WAVE30PART2_CACHE"), "set WAVE30PART2_CACHE")
    def test_release(self):
        cache = Path(os.environ["WAVE30PART2_CACHE"])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for dest in ("first", "second"):
                wave.build(cache, root / dest)
                raw = (root / dest / "evidence.json").read_bytes()
                self.assertEqual(
                    wave.pilot.sha(raw),
                    "55efa577a17ba706d89d82c0f613df525208a6273415a21125f5c009e735c571",
                )
                evidence = json.loads(raw)
                sources = root / dest / "sources"
                for record in evidence["archives"].values():
                    for item in record["members"]:
                        review_notices.checked(sources, item["path"], item["sha256"])
            self.assertEqual(evidence["packages"], {})
            owners = evidence["owners"]
            self.assertEqual(len(owners), 11)
            recipes = [
                {"cpv": cpv, "effective": {"LICENSE": info["license"]}}
                for cpv, info in owners.items()
            ]
            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            draft = review_notices.review(argparse.Namespace(
                recipes=root / "recipes", base_recipes=root / "base",
                evidence=root / "second/evidence.json", public_part=None,
                sources=sources, captures=root, out=root / "stage",
            ))
            self.assertCountEqual(draft["issues"], [
                f"{cpv}: {issue}" for cpv in owners
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            self.assertTrue(draft["review_required"])
            self.assertEqual(len(draft["files"]), 20)
            for cpv, info in owners.items():
                self.assertFalse(draft["owners"][cpv]["redistributable"])
                self.assertTrue(any(info["exceptions"][0] in w for w in draft["warnings"]))
                parts = [cpv.encode(), info["license"].encode()]
                for ref in info["upstream"]:
                    path = sources / ref["path"]
                    parts.extend([path.name.encode(), path.read_bytes()])
                notice = root / "stage/notices" / (cpv.replace("/", "__") + ".txt")
                self.assertEqual(notice.read_bytes(), b"\n\n".join(parts))


if __name__ == "__main__":
    unittest.main()
