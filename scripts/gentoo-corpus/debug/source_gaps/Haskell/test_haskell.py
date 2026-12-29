import hashlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import resolve


ROW = dict(cp="dev-haskell/glob", cpv="dev-haskell/glob-0.10.2-r1",
           tree_commit=resolve.TREE, use="amd64", restrict="test", license="BSD")
TEXT = 'CABAL_PN="Glob"\nCABAL_HACKAGE_REVISION=3\ninherit haskell-cabal\n'
PKG = "dev-haskell/glob/"
FILES = {PKG + "glob-0.10.2-r1.ebuild": TEXT.encode(),
         PKG + "Manifest": b"DIST glob-0.10.2.tar.gz 1 BLAKE2B bad SHA512 bad\n"}


class Haskell(unittest.TestCase):
    def test_gap(self):
        debug = dict(cpv="dev-haskell/b-1", build_ok=True, cases=1, bfd_exit=0)
        release = ["dev-haskell/a-1", "dev-haskell/a-1-r1", "dev-haskell/b-1", "dev-lang/ghc-1"]
        for failed in [dict(build_ok=False), dict(cases=0), dict(bfd_exit=1)]:
            rows = [debug, dict(debug, **failed, cpv=release[1])]
            self.assertEqual(resolve.missing(release, rows, [{"cpv": release[0]}]), {release[1]})

    def test_revision_and_case(self):
        base = "https://hackage.haskell.org/package/Glob-0.10.2/"
        self.assertEqual(resolve.plan(ROW, TEXT), {
            "glob-0.10.2.tar.gz": base + "Glob-0.10.2.tar.gz",
            "glob-0.10.2-rev3.cabal": base + "revision/3.cabal",
        })
        with self.assertRaises(ValueError):
            resolve.plan(ROW, TEXT + 'SRC_URI+=" unexpected"')

    def test_restricted(self):
        with patch("resolve.urlopen") as fetch:
            for key in ["mirror", "bindist", "fetch"]:
                with self.assertRaises(resolve.Restricted):
                    resolve.plan(ROW, TEXT + f'RESTRICT+=" {key}"')
                report = resolve.stage(dict(ROW, restrict=key), FILES, {}, None, None)
                self.assertEqual(report["status"], "restricted")
            fetch.assert_not_called()

    def test_partial_does_not_stage(self):
        with tempfile.TemporaryDirectory() as tmp, patch("resolve.archive") as archive:
            archive.return_value = (b"a", "https://example.org/file")
            result = resolve.stage(ROW, FILES, {}, None, Path(tmp))
            self.assertEqual(result["status"], "partial")
            self.assertIn("glob-0.10.2-rev3.cabal", result["errors"])
            archive.side_effect = ValueError("bad digest")
            result = resolve.stage(ROW, FILES, {}, None, Path(tmp))
            self.assertEqual(result["status"], "missing")
            self.assertEqual(list(Path(tmp).iterdir()), [])

    def test_staged_schema(self):
        files = dict(FILES)
        files[PKG + "Manifest"] += b"DIST glob-0.10.2-rev3.cabal 1 BLAKE2B bad SHA512 bad\n"
        with tempfile.TemporaryDirectory() as tmp, patch("resolve.archive") as archive:
            archive.return_value = (b"a", "https://example.org/file")
            out = Path(tmp)
            (out / "dev-haskell").mkdir()
            report = resolve.stage(ROW, files, {}, None, out)
            self.assertEqual(report["status"], "staged")
            table = resolve.pq.read_table(out / ROW["cpv"] / "sources.parquet")
            self.assertEqual(table.column_names, ["cpv", "file", "url", "sha256", "size", "license"])
            self.assertEqual(table.num_rows, 2)

    def test_integrity(self):
        fields = ["1", "BLAKE2B", hashlib.blake2b(b"a").hexdigest(),
                  "SHA512", hashlib.sha512(b"a").hexdigest()]
        resolve.verify(b"a", fields, dict(size=1, sha256=resolve.sha(b"a")))
        for i in (0, 2, 4):
            bad = fields.copy()
            bad[i] = "0"
            with self.assertRaises(ValueError):
                resolve.verify(b"a", bad)
        with self.assertRaises(ValueError):
            resolve.verify(b"a", fields, dict(size=1, sha256="bad"))


if __name__ == "__main__":
    unittest.main()
