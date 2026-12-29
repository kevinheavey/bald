import json
import os
import tempfile
import unittest
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

import terminal_base as tb


class TerminalBase(unittest.TestCase):
    def setUp(self):
        self.item = {
            "owner": tb.ZLIB,
            "path": "/usr/lib64/libz.so",
            "real_path": "/usr/lib64/libz.so.1.4",
            "symlinks": [{"link": "/usr/lib64/libz.so", "target": "libz.so.1.4"}],
            "size": 3,
            "sha256": tb.base.sha(b"abc"),
        }
        self.files = {self.item["real_path"]: b"abc"}
        self.links = {self.item["path"]: "libz.so.1.4"}
        self.contents = {
            "sym /usr/lib64/libz.so -> libz.so.1.4",
            "obj /usr/lib64/libz.so.1.4 900150983cd24fb0d6963f7d28e17f72",
        }

    def test_installed(self):
        tb.check_file(self.item, self.files, self.links, self.contents)
        for field, value in [
            ("real_path", "/other"),
            ("size", 4),
            ("sha256", "0" * 64),
        ]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                tb.check_file(
                    dict(self.item, **{field: value}),
                    self.files,
                    self.links,
                    self.contents,
                )
        for entry in self.contents:
            with self.assertRaises(ValueError):
                tb.check_file(
                    self.item, self.files, self.links, self.contents - {entry}
                )
        with self.assertRaisesRegex(ValueError, "symlink"):
            tb.check_file(
                self.item, self.files, {self.item["path"]: "other"}, self.contents
            )

    def test_conflicting_owner(self):
        def read(name):
            rows = [{"owners": [tb.base.NC], "sha256": self.item["sha256"], "size": 3}]
            if name == "invocations.parquet":
                rows = [{"inputs": [self.item]}]
            sink = pa.BufferOutputStream()
            pq.write_table(pa.Table.from_pylist(rows), sink)
            return sink.getvalue().to_pybytes()

        with self.assertRaisesRegex(ValueError, "owner"):
            tb.inputs(read)

    def test_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_text("untrusted")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                tb.pilot(root, {})

    def test_snapshot(self):
        data = json.loads(Path(__file__).with_name("evidence.json").read_bytes())
        self.assertTrue(data["review_required"])
        self.assertEqual(data["pilot_inputs"], [])
        self.assertEqual(set(data["owners"]), {tb.base.NC, tb.ZLIB})
        self.assertEqual(len(data["pool_inputs"]), 3)
        nc = data["owners"][tb.base.NC]
        self.assertEqual(nc["restrict"], "test test")
        self.assertEqual(nc["upstream"][0]["patch"], tb.base.PATCH)
        self.assertIn("Thomas E. Dickey", nc["attribution"][0])
        self.assertIn("Free Software Foundation", nc["attribution"][1])
        z = data["owners"][tb.ZLIB]
        self.assertEqual(z["restrict"], "")
        self.assertIn("Jean-loup Gailly and Mark Adler", z["attribution"][0])

    @unittest.skipUnless(os.getenv("TERMINAL_BASE_ROOT"), "needs pinned files")
    def test_real(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            tb.extract(
                Path(os.environ["TERMINAL_BASE_ROOT"]),
                Path(os.environ["TERMINAL_BASE_TAR"]),
                out,
            )
            self.assertEqual(
                (out / "base-evidence.json").read_bytes(),
                Path(__file__).with_name("evidence.json").read_bytes(),
            )


if __name__ == "__main__":
    unittest.main()
