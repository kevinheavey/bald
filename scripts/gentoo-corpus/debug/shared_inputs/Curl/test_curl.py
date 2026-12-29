"""Exercise the whole extraction with the pinned public fixture."""

import json
import os
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

import extract
import review_notices


class Curl(unittest.TestCase):
    def test_bad_pilot(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "SHA256SUMS").write_bytes(b"untrusted")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                extract.extract(root, root / "out")
            self.assertFalse((root / "out").exists())

    @unittest.skipUnless(os.getenv("CURL_FIXTURE"), "set CURL_FIXTURE per README")
    def test_release(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "out"
            extract.extract(Path(os.environ["CURL_FIXTURE"]), out)
            mapping = json.loads((out / "ownership.json").read_bytes())
            self.assertEqual(
                mapping["paths"],
                {
                    "/usr/lib64/libcurl.so": 2872,
                    "//usr/lib64/libcurl.so": 8,
                    "/usr/lib64/libcurl.so.4": 2,
                    "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libcurl.so": 39,
                },
            )
            self.assertEqual(len(mapping["case_input_owners"]), 2921)
            self.assertEqual(mapping["object"]["packages"], 215)
            cpv = extract.CPV
            evidence = out / "evidence.json"
            draft = json.loads(evidence.read_bytes())
            self.assertEqual(list(draft["owners"]), [cpv])
            self.assertEqual(draft["packages"], {})
            # A deliberately incomplete target exercises the installed side only.
            target = "app-test/example-1"
            recipes = out / "recipes.json"
            recipes.write_text(json.dumps([{"cpv": target, "effective": {}}]))
            args = Namespace(
                recipes=recipes,
                base_recipes=out / "base-recipes.json",
                evidence=evidence,
                sources=out / "sources",
                public_part=None,
                captures=out,
                out=out / "review",
            )
            result = review_notices.review(args)
            self.assertTrue(result["issues"])
            self.assertTrue(all(i.startswith(target) for i in result["issues"]))
            self.assertFalse(result["owners"][cpv]["redistributable"])
            self.assertEqual(len(result["owners"][cpv]["notices"]), 4)
            notice = (args.out / "notices/net-misc__curl-8.23.0-r1.txt").read_bytes()
            for term in (
                b"1996 - 2026",
                b"Internet Software Consortium",
                b"Alexander Peslyak",
                b"Linus Nielsen Feltzing",
            ):
                self.assertIn(term, notice)
            (args.sources / "COPYING").write_bytes(b"changed")
            args.out = out / "retry"
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                review_notices.review(args)


if __name__ == "__main__":
    unittest.main()
