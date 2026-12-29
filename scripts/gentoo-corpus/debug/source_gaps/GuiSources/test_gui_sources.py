"""Offline unit tests and optional verification of a complete scratch run."""

import hashlib
import json
import os
from pathlib import Path
import unittest

import pyarrow.parquet as pq

import resolve
from Libraries.resolve import verify


class GuiSources(unittest.TestCase):
    def test_exact_gap(self):
        a, b, c, d = [f"gui-apps/demo-{i}" for i in range(4)]
        debug = [dict(cpv=a, build_ok=True, bfd_exit=0, cases=1),
                 dict(cpv=b, build_ok=False, bfd_exit=1, cases=2),
                 dict(cpv=c, build_ok=True, bfd_exit=0, cases=0)]
        self.assertEqual(resolve.gap([a, b, b, c, d, "dev-libs/demo-1"], debug,
                                    [{"cpv": d}]), {b, c})

    def test_restricted_before_archive_selection(self):
        row = dict(cpv="app-arch/demo-1", cp="app-arch/demo", restrict="", use="")
        mapping = {row["cpv"]: ["demo.tar.gz"]}
        for flag in ("fetch", "mirror", "bindist"):
            recipe = f'RESTRICT="{flag}"'.encode()
            self.assertEqual(resolve.plans([row], {resolve.ebuild(row): recipe}, mapping), ({}, {}))
            self.assertEqual(resolve.plans([dict(row, restrict=flag)],
                                           {resolve.ebuild(row): b""}, mapping), ({}, {}))

    def test_shared_manifest_conflict(self):
        rows = [dict(cpv=f"app-editors/{p}-1", cp=f"app-editors/{p}", restrict="", use="")
                for p in ("vim", "gvim")]
        files = {resolve.ebuild(r): b"" for r in rows}
        for i, row in enumerate(rows):
            files[row["cp"] + "/Manifest"] = f"DIST vim.tar.gz {i}".encode()
        with self.assertRaisesRegex(ValueError, "conflicting"):
            resolve.plans(rows, files, {r["cpv"]: ["vim.tar.gz"] for r in rows})

    def test_corrupt_digest(self):
        path = Path(__file__)
        data = path.read_bytes()
        fields = ["DIST", path.name, str(len(data)), "BLAKE2B", hashlib.blake2b(data).hexdigest(),
                  "SHA512", hashlib.sha512(data).hexdigest()]
        for i in (2, 4, 6):
            bad = fields.copy()
            bad[i] = "0"
            with self.assertRaises(ValueError):
                verify(path, bad, None)

    @unittest.skipUnless(os.getenv("GUI_OUTPUT"), "set GUI_OUTPUT to check a real run")
    def test_staged_gap(self):
        root = Path(os.environ["GUI_OUTPUT"])
        table = pq.read_table(root / "sources.parquet")
        self.assertEqual(table.schema, resolve.SCHEMA)
        expected = {cpv: names for cpv, *names in map(
            str.split, Path(__file__).with_name("archives.txt").read_text().splitlines())}
        self.assertEqual(len(expected), 31)
        combined = []
        for cpv, names in expected.items():
            dest = root / cpv
            record = json.loads((dest / "recipe.json").read_text())
            config, = record["configurations"]
            self.assertEqual(config["tree_commit"], resolve.TREE)
            self.assertEqual(config["ebuild_sha256"], record["files"][resolve.ebuild(config)])
            for name, digest in record["files"].items():
                self.assertEqual(resolve.digest(dest / "tree" / name), digest)
            manifest = (dest / "tree" / config["cp"] / "Manifest").read_text().splitlines()
            rows = pq.read_table(dest / "sources.parquet").to_pylist()
            self.assertEqual([r["file"] for r in rows], names)
            for row in rows:
                self.assertEqual(row["cpv"], cpv)
                name = row["file"]
                fields, = [line.split() for line in manifest if line.startswith(f"DIST {name} ")]
                verify(dest / "build/distfiles" / name, fields, row)
            combined.extend(rows)
        self.assertEqual(table.to_pylist(), combined)


if __name__ == "__main__":
    unittest.main()
