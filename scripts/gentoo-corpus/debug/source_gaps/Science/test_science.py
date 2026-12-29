import hashlib
import json
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import pyarrow.parquet as pq


sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from source_gaps.Science import resolve as science


class ScienceTests(unittest.TestCase):
    def test_exact_gap(self):
        a, b = "sci-ml/a-1", "sci-mathematics/b-1"
        release = [a, a, b, "sci-ml/a-2", "sci-ml/b-2", "sci-libs/c-1"]
        debug = [dict(cpv=a, build_ok=False, cases=1),
                 dict(cpv=b, build_ok=True, cases=0),
                 dict(cpv="sci-ml/a-2", build_ok=True, cases=1)]
        self.assertEqual(science.gap(release, debug, {"sci-ml/b-2", "sci-ml/a-3"}), [b, a])

    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.cache = Path(root.name)
        self.out = self.cache / "out"
        self.row = dict(cpv="sci-mathematics/dataplot-20131220", restrict="", use="", license="test")
        self.files = [Path("dataplot-20131220.ebuild"), Path("Manifest")]
        (self.cache / self.files[0]).write_text("")
        self.names = science.EXCEPTIONS[self.row["cpv"]]
        digest = hashlib.blake2b(b"x").hexdigest()
        sha = hashlib.sha512(b"x").hexdigest()
        (self.cache / self.files[1]).write_text("".join(
            f"DIST {name} 1 BLAKE2B {digest} SHA512 {sha}\n" for name in self.names
        ))

    def recover(self):
        result = science.resolve(self.cache, self.row, self.files, {})
        return science.stage(self.cache, self.out, self.row, self.files, result)

    def test_no_restricted_download(self):
        (self.cache / self.files[0]).write_text('RESTRICT="test mirror"')
        with patch.object(science.lib, "download") as fetch:
            self.assertEqual(self.recover()["status"], "restricted")
            fetch.assert_not_called()

    def test_complete_or_no_rows(self):
        def download(url, path):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"x" if path.name in valid else b"y")

        valid = self.names[:1]
        with patch.object(science.lib, "download", download):
            self.assertEqual(self.recover()["status"], "partial")
            self.assertFalse(self.out.exists())
            valid = self.names
            self.assertEqual(self.recover()["status"], "staged")
        dest = self.out / self.row["cpv"]
        table = pq.read_table(dest / "sources.parquet")
        self.assertEqual(table.schema, science.sources.SOURCE_SCHEMA)
        record = json.loads((dest / "recipe.json").read_text())
        self.assertEqual(record["archives"], table.to_pylist())
        self.assertEqual(record["configurations"][0]["files"], self.names)
        for name in self.names:
            self.assertEqual((dest / "build/distfiles" / name).read_bytes(), b"x")


if __name__ == "__main__":
    unittest.main()
