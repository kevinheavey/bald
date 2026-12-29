"""Run directly with NUMA_FIXTURE pointing at fetch.sh output."""

import json
import os
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

import extract
import review_notices


class NumaTest(unittest.TestCase):
    def test_wrong_pack_range(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("dep.zst", "lib.zst", "provenance.json"):
                (root / name).write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                extract.extract(root, root / "stage")
            self.assertFalse((root / "stage").exists())

    @unittest.skipUnless(os.getenv("NUMA_FIXTURE"), "requires public release files")
    def test_release(self):
        with tempfile.TemporaryDirectory() as tmp:
            scratch = Path(tmp)
            out = scratch / "stage"
            extract.extract(Path(os.environ["NUMA_FIXTURE"]), out)
            mapping = json.loads((out / "mapping.json").read_bytes())
            rows = mapping["inputs"]
            self.assertEqual(len({r["case_id"] for r in rows}), 277)
            self.assertEqual(len({r["consumer"] for r in rows}), 12)
            self.assertEqual(
                Counter(r["path"] for r in rows),
                {
                    "/usr/lib64/libnuma.so": 197,
                    "/usr/lib64/libnuma.so.1": 80,
                },
            )
            self.assertEqual({r["owner"] for r in rows}, {extract.CPV})
            self.assertEqual(mapping["runtime_dependencies"], 26)
            self.assertFalse(mapping["redistributable"])
            # A deliberately incomplete target exercises just the installed side.
            recipes = scratch / "target.json"
            recipes.write_text('[{"cpv":"app-test/dummy-1","effective":{}}]')
            args = SimpleNamespace(
                recipes=recipes,
                base_recipes=out / "base-recipes.json",
                captures=scratch,
                sources=out,
                evidence=out / "evidence.json",
                public_part=None,
                out=scratch / "draft",
            )
            draft = review_notices.review(args)
            self.assertEqual(set(draft["uncovered"]), {"app-test/dummy-1"})
            owner = draft["owners"][extract.CPV]
            self.assertFalse(owner["redistributable"])
            self.assertEqual(owner["license"], "GPL-2")
            self.assertEqual(len(owner["notices"]), 3)
            self.assertIn("notices/LGPL-2.1.txt", owner["notices"])
            notice = (args.out / "notices/sys-process__numactl-2.0.19.txt").read_bytes()
            self.assertIn(
                b"SGI publishes it under the terms of the GNU General Public License, v2",
                notice,
            )
            self.assertIn(b"Copyright 2010 Intel Corporation", notice)
            (out / "Numa/libnuma.c.2.txt").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                review_notices.review(args)


if __name__ == "__main__":
    unittest.main()
