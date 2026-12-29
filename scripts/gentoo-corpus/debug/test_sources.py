"""Offline fixtures for sources.py, using the public release column names."""

import hashlib
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import pyarrow as pa
import pyarrow.parquet as pq

import sources

CPV = "cat/pkg-1-r1"
EBUILD = "gentoo/cat/pkg/pkg-1-r1.ebuild"
ARCHIVE = "distfiles/ab/pkg.tar"
PATCH = "gentoo/cat/pkg/files/fix.patch"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class SourceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cache = Path(tmp.name)
        self.root = self.cache / sources.REV
        for name in [EBUILD, ARCHIVE, PATCH, "gentoo/cat/pkg/Manifest"]:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("exit 1\n")
        self.config = dict(cpv=CPV, use="a b", ebuild=EBUILD, base_recipe=False,
                           ebuild_sha256=digest(self.root / EBUILD), files=[ARCHIVE])
        self.source = dict(cpv=CPV, file=ARCHIVE, sha256=digest(self.root / ARCHIVE),
                           size=7, license="GPL-2")
        self.out = self.cache / "out"

    def index(self):
        for name, rows in [
            ("configurations", [self.config, dict(self.config, use="a", files=[])]),
            ("sources", [self.source]),
        ]:
            pq.write_table(pa.Table.from_pylist(rows), self.root / (name + ".parquet"))
        sums = self.root / "SHA256SUMS"
        sums.write_text("".join(f"{digest(p)}  {p.relative_to(self.root)}\n"
                                for p in self.root.rglob("*") if p.is_file()))
        self.pin = digest(sums)

    def run_cli(self, *args, ok=False):
        with patch.object(sources, "SUMS", self.pin), patch.object(
            sources, "urlopen", side_effect=AssertionError("network")
        ), redirect_stdout(StringIO()):
            code = sources.main(["--offline", "--cache", str(self.cache),
                                 "--out", str(self.out), *args])
        self.assertEqual(code, 0 if ok else 1)
        return json.loads((self.out / "report.json").read_text())

    def test_mixed_requests(self):
        self.index()
        good, missing = self.run_cli(CPV, "cat/pkg-1")
        self.assertEqual((good["configurations"], good["archives"]), (2, 1))
        self.assertIn("no exact CPV", missing["reason"])
        stage = self.out / CPV
        self.assertTrue((stage / "tree/cat/pkg/files/fix.patch").exists())
        self.assertEqual((stage / "build/distfiles/pkg.tar").read_bytes(), b"exit 1\n")
        row, = pq.read_table(stage / "sources.parquet").to_pylist()
        self.assertEqual(row["file"], "pkg.tar")
        self.assertEqual(row["sha256"], self.source["sha256"])

    def test_archive_free_use(self):
        self.index()
        (self.root / ARCHIVE).unlink()
        row, = self.run_cli("--use", "a", CPV, ok=True)
        self.assertEqual(row["archives"], 0)

    def test_no_other_owner(self):
        self.source["cpv"] = "cat/pkg-1"
        self.index()
        self.assertIn("no sources.parquet record", self.run_cli(CPV)[0]["reason"])
        self.assertFalse((self.out / CPV).exists())

    def test_corrupt_archive(self):
        self.index()
        (self.root / ARCHIVE).write_bytes(b"exit 2\n")
        self.assertIn("SHA-256 mismatch", self.run_cli(CPV)[0]["reason"])
        self.assertFalse((self.out / CPV).exists())

    def test_size(self):
        self.source["size"] += 1
        self.index()
        self.assertIn("size mismatch", self.run_cli(CPV)[0]["reason"])

    def test_ebuild_index_disagreement(self):
        self.config["ebuild_sha256"] = "0" * 64
        self.index()
        self.assertIn("inconsistent", self.run_cli(CPV)[0]["reason"])

    def test_index_pin(self):
        self.index()
        (self.root / "sources.parquet").write_bytes(b"bad")
        self.assertIn("SHA-256 mismatch", self.run_cli(CPV)[0]["reason"])

    def test_restricted(self):
        path = self.root / EBUILD
        path.write_text('RESTRICT="test\n fetch"\n')
        self.config["ebuild_sha256"] = digest(path)
        self.index()
        (self.root / ARCHIVE).unlink()
        self.assertEqual(self.run_cli(CPV)[0]["status"], "restricted")


if __name__ == "__main__":
    unittest.main()
