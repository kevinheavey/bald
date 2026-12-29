"""Offline checks. Set INTL_BASE_INPUTS for the pinned runtime test."""

from argparse import Namespace
import bz2
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest

import intl_base as intl


class IntlBaseTest(unittest.TestCase):
    def test_manifest_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "SHA256SUMS"
            path.write_bytes(b"other pilot")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                intl.manifest(path, intl.MANIFEST)

    def test_ownership(self):
        real, soname, link = intl.library_paths(intl.NSL)
        data = b"\x7fELFsample"
        digest = hashlib.md5(data, usedforsecurity=False).hexdigest()
        target = Path(real).name
        contents = (
            f"obj {real} {digest} 1\nsym {soname} -> {target} 1\n"
            f"sym {link} -> {target} 1\nobj /usr/lib64/libnsl.so.1 abc 1\n"
        ).encode()
        files = {real: data, soname: target, link: target}
        paths = intl.ownership(intl.NSL, contents, files)
        self.assertEqual(files.keys(), paths.keys())
        self.assertEqual(paths[link]["sha256"], intl.sha(data))
        for bad in [contents + contents, b"", contents.replace(digest.encode(), b"x")]:
            with self.assertRaises(ValueError):
                intl.ownership(intl.NSL, bad, files)
        files[link] = "libnsl.so.1"
        with self.assertRaisesRegex(ValueError, "unexpected link"):
            intl.ownership(intl.NSL, contents, files)

    def test_saved_declarations(self):
        cpv = intl.IDN
        prefix = f"var/db/pkg/{cpv}/"
        archive = {"a": {"file": "a", "url": intl.base.URL + "a"}}
        vdb = {prefix + "libidn2-2.3.8.ebuild": b"test"}

        def check(saved):
            vdb[prefix + "environment.bz2"] = bz2.compress(saved)
            return intl.recipe(cpv, vdb, archive)

        a = b'declare -x A="a"\n'
        with self.assertRaisesRegex(ValueError, "RESTRICT"):
            check(a)
        with self.assertRaisesRegex(ValueError, "conflicting"):
            check(a + b'declare RESTRICT="bindist"')
        with self.assertRaisesRegex(ValueError, "archive mismatch"):
            check(b'declare -x A="b"\ndeclare RESTRICT=""')
        self.assertEqual(check(a + b'declare RESTRICT=""')[1], "")

    def test_consecutive_comments(self):
        header = b"/* Copyright */\n/* Original code license */\n"
        self.assertEqual(intl.excerpt("punycode.c", header + b"#include"), header)
        with self.assertRaisesRegex(ValueError, "missing header"):
            intl.excerpt("yp_xdr.c", b"/* other */")

    @unittest.skipUnless(os.getenv("INTL_BASE_INPUTS"), "requires pinned local data")
    def test_pinned(self):
        import review_metadata
        import review_notices

        root = Path(os.environ["INTL_BASE_INPUTS"])
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "stage"
            digest = intl.stage(root, out)
            self.assertEqual(
                digest,
                "5ca3891f4ee0448bf4cb2995b88b9341ed4e7d32fa108366669a1ebf6e0b3cd9",
            )
            recipes = out / "base-recipes.json"
            self.assertEqual(
                intl.sha((out / "base-evidence.json").read_bytes()),
                "3d60eb65518ac11e29b697ab39065e03c41f76f4caa8aea940b96f135577c685",
            )
            evidence = json.loads((out / "base-evidence.json").read_bytes())
            rows = review_metadata.pool(b"[]", [(digest, recipes)], set(intl.NOTICES))
            self.assertEqual(set(rows), set(intl.NOTICES))
            self.assertEqual(set(evidence["owners"]), set(rows))
            self.assertTrue(evidence["review_required"])
            self.assertNotIn("packages", evidence)
            self.assertEqual(len(evidence["installed_paths"]), 9)
            mismatches = [
                gap.split(":")[0] for gap in evidence["gaps"] if "ebuild differs" in gap
            ]
            self.assertEqual(mismatches, [intl.IDN, intl.NSL])
            # The notice reviewer needs a target. Leave it deliberately incomplete.
            target = "test/dummy-1"
            (out / "target").write_text(json.dumps([dict(cpv=target, effective={})]))
            (out / "input").write_text(
                json.dumps(dict(packages={}, owners=evidence["owners"]))
            )
            draft = review_notices.review(
                Namespace(
                    recipes=out / "target",
                    base_recipes=recipes,
                    evidence=out / "input",
                    sources=out,
                    captures=out,
                    public_part=None,
                    out=Path(tmp) / "draft",
                )
            )
            self.assertTrue(draft["issues"])
            self.assertTrue(
                all(target in issue for issue in draft["issues"]), draft["issues"]
            )
            for cpv, owner in evidence["owners"].items():
                self.assertFalse(draft["owners"][cpv]["redistributable"])
                self.assertEqual(owner["restrict"], "")
                self.assertEqual(rows[cpv]["flags"]["LICENSE"], owner["license"])
                for item in [*owner["texts"].values(), *owner["upstream"]]:
                    review_notices.checked(out, item["path"], item["sha256"])
            for path, text in [
                ("libidn2-2.3.8/lib/punycode.c", "Adam M. Costello"),
                ("libidn2-2.3.8/COPYING.unicode", "Unicode, Inc."),
                ("libnsl-2.0.1/src/yp_xdr.c", "Oracle America"),
                ("libunistring-1.4.2/doc/libunistring.texi", "no Invariant Sections"),
            ]:
                self.assertIn(text, (out / "upstream" / path).read_text())


if __name__ == "__main__":
    unittest.main()
