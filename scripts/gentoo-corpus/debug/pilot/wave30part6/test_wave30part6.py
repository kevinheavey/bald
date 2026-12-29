"""Run directly. Set WAVE30PART6_CACHE for pinned archive integration."""

import argparse
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

import extract_wave30part6 as wave

sys.path.insert(0, str(wave.HERE.parents[1]))
import review_notices


class Wave30Part6(unittest.TestCase):
    def test_bad_index(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                wave.build(root, root / "out")
            self.assertFalse((root / "out").exists())

    def test_duplicate_member(self):
        data = io.BytesIO()
        with tarfile.open(fileobj=data, mode="w") as archive:
            for _ in range(2):
                archive.addfile(tarfile.TarInfo("root/file"))
        target = {"root": "root", "members": {"all": ["file"]}}
        with self.assertRaisesRegex(ValueError, "duplicate member"):
            wave.selections(data.getvalue(), target, None)

    @unittest.skipUnless(os.getenv("WAVE30PART6_CACHE"), "set WAVE30PART6_CACHE")
    def test_release(self):
        cache = Path(os.environ["WAVE30PART6_CACHE"])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            repeat = root / "repeat"
            wave.build(cache, out)
            wave.build(cache, repeat)
            evidence = out / "evidence.json"
            raw = evidence.read_bytes()
            self.assertEqual(raw, (repeat / "evidence.json").read_bytes())
            self.assertEqual(wave.pilot.sha(raw),
                             "e10bad7b05d3cc429913afd7ab22ce0bd013453e67f0e10b39512f980a7a896f")
            doc = json.loads(raw)
            self.assertEqual(doc["packages"], {})
            owners = doc["owners"]
            self.assertEqual(len(owners), 11)
            recipes = []
            for cpv, owner in owners.items():
                self.assertNotIn("restrict", owner)
                recipes.append({"cpv": cpv, "effective": {"LICENSE": owner["license"]}})
                upstream = {}
                for item in owner["upstream"] + list(owner["texts"].values()):
                    path = Path("sources") / item["path"]
                    data = (out / path).read_bytes()
                    self.assertEqual(data, (repeat / path).read_bytes())
                    self.assertEqual(wave.pilot.sha(data), item["sha256"])
                    if item in owner["upstream"]:
                        upstream[item["sha256"]] = data
                source = doc["archives"][cpv]
                with tarfile.open(cache / source["path"]) as archive:
                    seen = set()
                    for name, member in source["members"].items():
                        data = archive.extractfile(name).read()
                        self.assertEqual(wave.pilot.sha(data), member["sha256"])
                        for span, digest in member["excerpts"].items():
                            selected = data
                            if span != "all":
                                first, last = map(int, span.split("-"))
                                selected = b"".join(data.splitlines(True)[first - 1:last])
                            self.assertEqual(selected, upstream[digest], name)
                            seen.add(digest)
                    self.assertEqual(seen, upstream.keys())

            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            stage = root / "stage"
            draft = review_notices.review(argparse.Namespace(
                recipes=root / "recipes", base_recipes=root / "base",
                evidence=evidence, sources=out / "sources", public_part=None,
                captures=root, out=stage,
            ))
            self.assertCountEqual(draft["issues"], [
                f"{cpv}: {issue}" for cpv in owners
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            self.assertTrue(draft["review_required"])
            self.assertEqual(len(draft["files"]), 20)
            for cpv, owner in owners.items():
                self.assertFalse(draft["owners"][cpv]["redistributable"])
                self.assertTrue(any(owner["exceptions"][0] in w for w in draft["warnings"]))
                combined = [cpv.encode(), owner["license"].encode()]
                for item in owner["upstream"]:
                    path = out / "sources" / item["path"]
                    combined.extend([path.name.encode(), path.read_bytes()])
                notice = stage / "notices" / (cpv.replace("/", "__") + ".txt")
                self.assertEqual(notice.read_bytes(), b"\n\n".join(combined))
            for name, phrase in (
                ("app-admin__sud-1.3-r3", b"when this file is copied by Bison"),
                ("net-misc__pen-0.34.1-r1", b"OpenSSL library under certain conditions"),
                ("app-editors__jupp-3.1_p41-r1", b"Generated from the UCD 15.0.0"),
                ("dev-lang__yasm-1.3.0-r2", b"Programs generated by re2c"),
                ("media-gfx__psftools-1.0.10", b"as long as this notice remains"),
            ):
                self.assertIn(phrase, (stage / "notices" / (name + ".txt")).read_bytes())


if __name__ == "__main__":
    unittest.main()
