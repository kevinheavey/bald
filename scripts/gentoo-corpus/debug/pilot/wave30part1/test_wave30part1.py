"""Run directly. Set WAVE30PART1_CACHE for offline checks of real bytes."""

import argparse
import json
import os
from pathlib import Path
import tempfile
import unittest

import extract_wave30 as pilot
import review_notices


class Wave30Part1(unittest.TestCase):
    def test_bad_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"incorrect")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                pilot.build(root, root / "out")
            self.assertFalse((root / "out").exists())

    @unittest.skipUnless(os.getenv("WAVE30PART1_CACHE"), "needs verified release cache")
    def test_release(self):
        cache = Path(os.environ["WAVE30PART1_CACHE"])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "first"
            pilot.build(cache, out)
            pilot.build(cache, root / "again")
            for name, digest in (
                ("owners.json", "1162d2315d127cf25375cd82fa77e8cb1994fb8bf3490cdc3868487755a32e4d"),
                ("provenance.json", "25ddc51af56254030822c457b3fd8092450e371eb34d890ff5b6ddef4cf47b89"),
            ):
                data = (out / name).read_bytes()
                self.assertEqual(pilot.sha(data), digest)
                self.assertEqual(data, (root / "again" / name).read_bytes())

            evidence = json.loads((out / "owners.json").read_bytes())
            archives = json.loads((out / "provenance.json").read_bytes())["archives"]
            self.assertEqual(evidence["packages"], {})
            self.assertEqual(len(archives), 11)
            recipes = []
            for cpv, owner in evidence["owners"].items():
                self.assertNotIn("restrict", owner)
                self.assertTrue(owner["exceptions"])
                recipes.append({"cpv": cpv, "effective": {"LICENSE": owner["license"]}})
                archive = archives[cpv]
                raw = (cache / archive["path"]).read_bytes()
                self.assertEqual(pilot.sha(raw), archive["sha256"])
                files = dict(pilot.regular_files(raw))
                self.assertEqual(archive["members"], {k: pilot.sha(v) for k, v in files.items()})
                self.assertEqual({i["path"] for i in owner["upstream"]},
                                 {i["path"] for i in archive["notices"]})
                for item in archive["notices"]:
                    content = files[item["member"]]
                    if item["lines"] != "all":
                        start, end = map(int, item["lines"].split("-"))
                        content = b"".join(content.splitlines(True)[start - 1:end])
                    self.assertEqual(pilot.sha(content), item["sha256"])
                    for run in (out, root / "again"):
                        self.assertEqual((run / "sources" / item["path"]).read_bytes(), content)

            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            stage = root / "stage"
            result = review_notices.review(argparse.Namespace(
                recipes=root / "recipes", base_recipes=root / "base", captures=root,
                evidence=out / "owners.json", sources=out / "sources", public_part=None, out=stage,
            ))
            self.assertCountEqual(result["issues"], [
                f"{cpv}: {issue}" for cpv in archives
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            self.assertTrue(result["review_required"])
            for cpv, owner in result["owners"].items():
                self.assertFalse(owner["redistributable"])
                notice = (stage / "notices" / (cpv.replace("/", "__") + ".txt")).read_bytes()
                for item in archives[cpv]["notices"]:
                    self.assertIn((out / "sources" / item["path"]).read_bytes(), notice)


if __name__ == "__main__":
    unittest.main()
