import hashlib
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from python_gap import gap
from resolve import select, stage, verify


class PythonGapTests(unittest.TestCase):
    def test_exact_subtractions(self):
        a, b, c, d = [f"dev-python/test-{n}" for n in range(4)]
        debug = [
            dict(cpv=a, build_ok=True, cases=1),
            dict(cpv=b, build_ok=False, cases=1),
            dict(cpv=c, build_ok=True, cases=0),
        ]
        self.assertEqual(gap([a, b, c, c, d, "dev-python2/test-1"], debug, [{"cpv": d}]), [b, c])

    def test_manifest(self):
        with TemporaryDirectory() as tmp:
            archive = Path(tmp) / "test.tar.gz"
            archive.write_bytes(b"abc")
            fields = [
                "DIST",
                archive.name,
                "3",
                "BLAKE2B",
                hashlib.blake2b(b"abc").hexdigest(),
                "SHA512",
                hashlib.sha512(b"abc").hexdigest(),
            ]
            verify(archive, " ".join(fields))
            for i in [1, 2, 4, 6]:
                bad = fields.copy()
                bad[i] = "0"
                with self.assertRaises(ValueError):
                    verify(archive, " ".join(bad))

    def test_reviewed_selection(self):
        row = dict(cp="dev-python/pydantic", cpv="dev-python/pydantic-2.14.3", use="")
        recipe = 'CRATES="example-lib@1.2.3"\nSRC_URI+="${CARGO_CRATE_URIS}"'
        self.assertEqual(
            list(select(row, recipe)),
            ["pydantic-2.14.3.tar.gz", "pydantic_core-2.50.4.tar.gz", "example-lib-1.2.3.crate"],
        )
        row["use"] = "verify-provenance"
        with self.assertRaises(ValueError):
            select(row, recipe)

    @patch("resolve.archive")
    def test_incomplete_never_staged(self, archive):
        row = dict(
            cp="dev-python/pypy-exe",
            cpv="dev-python/pypy-exe-8.0.1",
            use="",
            restrict="mirror",
            license="MIT",
        )
        with TemporaryDirectory() as tmp, ThreadPoolExecutor(1) as pool:
            root = Path(tmp)
            files = [Path("test.ebuild"), Path("Manifest")]
            for path in files:
                (root / path).touch()
            args = row, files, root, {}, root / "out", pool
            self.assertEqual(stage(*args)["status"], "restricted")
            archive.assert_not_called()
            row["restrict"] = "test"
            archive.side_effect = ValueError("not found")
            self.assertEqual(stage(*args)["status"], "missing")
            archive.side_effect = [(root / files[0], "https://example.org"), ValueError("bad hash")]
            self.assertEqual(stage(*args)["status"], "partial")
            self.assertFalse((root / "out").exists())


if __name__ == "__main__":
    unittest.main()
