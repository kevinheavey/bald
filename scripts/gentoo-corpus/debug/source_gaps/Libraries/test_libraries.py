import hashlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import pyarrow as pa
import pyarrow.parquet as pq

import resolve as lib


class Libraries(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)

    def test_gap(self):
        def table(name, **columns):
            path = self.root / name
            pq.write_table(pa.table(columns), path)
            return path

        a, b, c = "dev-libs/a-1", "dev-cpp/b-2", "sci-libs/c-3"
        inv = table("inv", cpv=[a, a, b, c, "media-libs/d-1"])
        debug = table("debug", cpv=[a, b], build_ok=[False, True])
        src = table("src", cpv=["dev-libs/a-2", c], file=["a.tar", "c.tar"])
        pkg = table(
            "pkg",
            cpv=[a],
            cp=["dev-libs/a"],
            license=["BSD"],
            restrict=[""],
            tree_commit=[lib.TREE],
            use=[""],
        )
        gap, shared = lib.gap(inv, pkg, [debug], src)
        self.assertEqual([r["cpv"] for r in gap], [a])
        self.assertIn("a.tar", shared)

    def test_restrictions(self):
        self.assertTrue(lib.restricted({"restrict": "mirror"}, ""))
        self.assertTrue(lib.restricted({"restrict": ""}, 'RESTRICT+=" foo? ( fetch )"'))
        self.assertFalse(
            lib.restricted({"restrict": "test"}, 'RESTRICT="!test? ( test )"')
        )
        with patch.object(lib, "download", side_effect=lib.Restricted("403")) as get:
            result = lib.archive(self.root, "file", {}, [])
            self.assertEqual(lib.status([result]), "restricted")
            get.assert_called_once()

    def test_integrity(self):
        path = self.root / "archive"
        path.write_bytes(b"abc")
        fields = [
            "DIST",
            "archive",
            "3",
            "BLAKE2B",
            hashlib.blake2b(b"abc").hexdigest(),
            "SHA512",
            hashlib.sha512(b"abc").hexdigest(),
        ]
        sha = hashlib.sha256(b"abc").hexdigest()
        self.assertEqual(lib.verify(path, fields, {"size": 3, "sha256": sha}), sha)
        for index in (2, 4, 6):
            wrong = fields.copy()
            wrong[index] = "0"
            with self.assertRaises(ValueError):
                lib.verify(path, wrong, None)
        with self.assertRaises(ValueError):
            lib.verify(path, fields, {"size": 3, "sha256": "bad"})

    def test_completeness(self):
        good = {"sha256": "ok"}
        bad = {"errors": ["404"]}
        self.assertEqual(lib.status([bad]), "missing")
        self.assertEqual(lib.status([good, bad]), "partial")
        self.assertEqual(lib.status([good]), "resolved")
        self.assertEqual(lib.names_for("dev-libs/a-1-r3", {}), ["a-1.tar.gz"])


if __name__ == "__main__":
    unittest.main()
