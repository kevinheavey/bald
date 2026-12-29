"""Focused offline checks and optional audit of a real resolver run."""

import hashlib
import json
import os
import tempfile
import unittest
from pathlib import Path

import resolve as worker


class SystemSources(unittest.TestCase):
    def test_gap(self):
        release = [
            "sys-apps/a-1",
            "sys-apps/a-1",
            "sys-apps/a-2",
            "sys-libs/b-1",
            "sys-cluster/c-2",
            "sys-fs/d-3",
            "sys-apps-extra/e-1",
            "dev-libs/a-1",
        ]
        debug = [
            dict(cpv="sys-apps/a-2", build_ok=True, bfd_exit=0, cases=1),
            dict(cpv="sys-cluster/c-2", build_ok=False, bfd_exit=1, cases=1),
            dict(cpv="sys-apps/a-1", build_ok=True, bfd_exit=0, cases=0),
        ]
        self.assertEqual(
            worker.gap(
                release, debug, [{"cpv": "sys-fs/d-3"}], [{"cpv": "sys-libs/b-1", "files": []}]
            ),
            {"sys-apps/a-1", "sys-cluster/c-2"},
        )

    def test_plan(self):
        row = dict(cp="sys-apps/a", cpv="sys-apps/a-1", restrict="")
        files = {
            worker.ebuild(row): b'CRATES="dep@1.0"',
            "sys-apps/a/Manifest": b"DIST a.tar.gz 1\nDIST dep-1.0.crate 3\nDIST dep-2.0.crate 4",
        }
        self.assertEqual(list(worker.plan(row, files, ["a.tar.gz"])), ["a.tar.gz", "dep-1.0.crate"])
        with self.assertRaises(ValueError):
            worker.plan(row, files, ["missing"])
        with self.assertRaises(worker.lib.Restricted):
            worker.plan(dict(row, restrict="mirror"), files, ["a.tar.gz"])
        files[worker.ebuild(row)] = b'RESTRICT+=" fetch "'
        with self.assertRaises(worker.lib.Restricted):
            worker.plan(row, files, ["a.tar.gz"])

    def test_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "archive"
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
            for index in (2, 4, 6):
                bad = fields.copy()
                bad[index] = "0"
                with self.assertRaises(ValueError):
                    worker.lib.verify(path, bad, None)
            with self.assertRaises(ValueError):
                worker.lib.verify(path, fields, dict(size=3, sha256="bad"))

    @unittest.skipUnless(
        os.environ.get("SYSTEM_SOURCES_OUT"), "set output and cache to audit actual gap"
    )
    def test_actual_gap(self):
        out = Path(os.environ["SYSTEM_SOURCES_OUT"])
        rows, files, shared = worker.inputs(Path(os.environ["SYSTEM_SOURCES_CACHE"]))
        self.assertEqual(len(rows), 30)
        table = worker.pq.read_table(out / "sources.parquet")
        self.assertEqual(table.schema, worker.lib.SCHEMA)
        self.assertEqual(table.num_rows, 233)
        records = table.to_pylist()
        self.assertEqual(len({(a["cpv"], a["file"]) for a in records}), 233)
        self.assertEqual(set(table["cpv"].to_pylist()), {r["cpv"] for r in rows})
        self.assertEqual(len(set(table["file"].to_pylist())), 219)
        for row in rows:
            dest = out / row["cpv"]
            recipe = json.loads((dest / "recipe.json").read_text())
            self.assertIn(worker.ebuild(row), recipe["files"])
            self.assertIn(row["cp"] + "/Manifest", recipe["files"])
            for name, digest in recipe["files"].items():
                self.assertEqual((dest / "tree" / name).read_bytes(), files[name])
                self.assertEqual(worker.snapshot.sha(files[name]), digest)
            manifest = {
                line.split()[1]: line.split()
                for line in files[row["cp"] + "/Manifest"].decode().splitlines()
                if line.startswith("DIST ")
            }
            items = [a for a in records if a["cpv"] == row["cpv"]]
            self.assertEqual(items, recipe["archives"])
            self.assertEqual(items, worker.pq.read_table(dest / "sources.parquet").to_pylist())
            for item in items:
                name = item["file"]
                path = dest / "build/distfiles" / name
                self.assertEqual(
                    worker.lib.verify(path, manifest[name], shared.get(name)), item["sha256"]
                )


if __name__ == "__main__":
    unittest.main()
