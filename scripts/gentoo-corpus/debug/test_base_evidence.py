"""Offline unit tests and optional pinned snapshot integration."""

import bz2
import io
import json
import os
import tarfile
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

import base_evidence as base


class Evidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_installed_recipe_and_restrictions(self):
        prefix = "var/db/pkg/" + base.BIN + "/"
        env = bz2.compress(b'declare RESTRICT="test"\ndeclare -x A="a.tar"\n')
        files = {
            prefix + "environment.bz2": env,
            prefix + "binutils-2.47.ebuild": b"ebuild",
            prefix + "RESTRICT": b"test test",
            prefix + "LICENSE": b"GPL-3+",
        }
        entry = {"file": "a.tar", "url": base.URL + "a.tar"}
        index = {"a.tar": entry}
        row, value = base.recipe(base.BIN, files, None, index)
        self.assertEqual(value, "test test")
        self.assertEqual(row["archives"], [entry])
        with self.assertRaisesRegex(ValueError, "release mismatch"):
            base.recipe(base.BIN, files, row, {})
        files[prefix + "binutils-2.47.ebuild"] = b"other"
        with self.assertRaisesRegex(ValueError, "recipe mismatch"):
            base.recipe(base.BIN, files, row, index)
        del files[prefix + "RESTRICT"]
        with self.assertRaisesRegex(ValueError, "conflicting RESTRICT"):
            base.recipe(base.BIN, files, row, index)

    def test_manifest_and_runtime(self):
        path = self.root / "SHA256SUMS"
        path.write_bytes(b"substituted")
        with self.assertRaisesRegex(ValueError, "part-01"):
            base.public(self.root)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            base.verify(path, "0" * 64)

    def test_links_and_duplicates(self):
        path = self.root / "archive"
        for target in ("../../unexpected", "COPYING.LESSERv2"):
            with tarfile.open(path, "w") as tar:
                link = tarfile.TarInfo("glibc-2.43/COPYING.LIB")
                link.type = tarfile.SYMTYPE
                link.linkname = target
                tar.addfile(link)
            if target.startswith(".."):
                with self.assertRaisesRegex(ValueError, "link"):
                    base.members(path, [link.name])
            else:
                self.assertEqual(base.members(path, [link.name]), {link.name: None})
        with tarfile.open(path, "w") as tar:
            for _ in range(2):
                entry = tarfile.TarInfo("COPYING")
                entry.size = 1
                tar.addfile(entry, io.BytesIO(b"x"))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            base.members(path, ["COPYING"])

    def test_header_requires_exception(self):
        data = b"/* Copyright General Public License */\n#include <x>"
        with self.assertRaisesRegex(ValueError, "exception"):
            base.header("libgcc/crtstuff.c", data)
        self.assertEqual(
            base.header("lto-plugin/lto-plugin.c", data), data.split(b"#")[0]
        )

    def test_no_target_or_duplicate(self):
        for selection in [["app-text/tree-2.2.1"], [base.GCC, base.GCC]]:
            with self.assertRaisesRegex(ValueError, "owner"):
                base.stage(Namespace(owner=selection))

    @unittest.skipUnless(os.getenv("BASE_EVIDENCE_FIXTURE"), "local public inputs")
    def test_pinned_integration(self):
        import review_metadata as metadata
        import review_notices as notices

        part = Path(os.environ["BASE_EVIDENCE_FIXTURE"])
        out = self.root / "stage"
        dist = part / "dist"
        digest = base.stage(
            Namespace(
                public_part=part,
                base_tar=part / "base.tar",
                source_index=part / "sources.parquet",
                distfiles=dist,
                owner=None,
                out=out,
            )
        )
        recipes = out / "base-recipes.json"
        evidence = json.loads((out / "base-evidence.json").read_bytes())
        rows = metadata.pool(
            (part / "base-recipes.json").read_bytes(),
            [(digest, recipes)],
            set(base.MEMBERS),
        )
        self.assertEqual(rows.keys(), base.MEMBERS.keys())
        self.assertEqual(evidence["installed_only"], [base.BIN])
        self.assertNotIn("packages", evidence)
        self.assertTrue(evidence["review_required"])
        index = base.release_index(
            part / "sources.parquet", evidence["source_index_sha256"], rows
        )
        errors = []
        for cpv, row in rows.items():
            metadata.check_flags(cpv, row["flags"], evidence["owners"])
            entries = {
                (cpv, n): (a["url"].removeprefix(base.URL), a["sha256"], a["size"])
                for n, a in index[cpv].items()
            }
            metadata.archives(cpv, row["archives"], entries, base.URL, dist, errors)
        self.assertFalse(errors)
        # A deliberately incomplete synthetic target exercises the base side only.
        target = "test/dummy-1"
        (out / "dummy").write_text(json.dumps([{"cpv": target, "effective": {}}]))
        evidence["packages"] = {}
        (out / "input").write_text(json.dumps(evidence))
        draft = notices.review(
            Namespace(
                recipes=out / "dummy",
                base_recipes=recipes,
                evidence=out / "input",
                captures=out,
                sources=out,
                public_part=None,
                out=self.root / "draft",
            )
        )
        self.assertTrue(draft["issues"])
        self.assertTrue(
            all(target in issue for issue in draft["issues"]), draft["issues"]
        )
        for cpv in rows:
            self.assertFalse(draft["owners"][cpv]["redistributable"])
            self.assertTrue(draft["owners"][cpv]["notices"])


if __name__ == "__main__":
    unittest.main()
