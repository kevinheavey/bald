"""Offline checks and optional integration check for the pinned BuildSources run."""

import hashlib
import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import pyarrow.parquet as pq

import resolve as worker


class BuildSourcesTests(unittest.TestCase):
    def test_gap(self):
        a, b, c = ("dev-build/tool-1", "dev-build/tool-1-r1", "dev-java/tool-2")
        debug = [{"cpv": a, "exit": 0}, {"cpv": b, "exit": 1}]
        self.assertEqual(
            worker.gap([a, b, b, c, "dev-lang/tool-1"], debug, [{"cpv": c}]), [b]
        )

    def setUp(self):
        self.row = {
            "cpv": "dev-vcs/p-1-r2",
            "cp": "dev-vcs/p",
            "use": "",
            "restrict": "",
            "tree_commit": worker.TREE,
            "license": "MIT",
        }
        self.mapping = {self.row["cpv"]: ["a", "b"]}
        self.files = {
            "dev-vcs/p/p-1-r2.ebuild": b"RESTRICT=test",
            "dev-vcs/p/Manifest": b"DIST a 1\nDIST b 2\n",
        }

    def test_restricted_before_download(self):
        for key in ("fetch", "mirror", "bindist"):
            row = dict(self.row, restrict=key)
            self.assertEqual(worker.plan([row], self.files, self.mapping), ({}, {}))
        self.files[worker.ebuild(self.row)] = b'RESTRICT+=" fetch"'
        self.assertEqual(worker.plan([self.row], self.files, self.mapping), ({}, {}))

    def test_pin_and_manifest(self):
        for row in (dict(self.row, tree_commit="new"), dict(self.row, use="minimal")):
            with self.assertRaises(ValueError):
                worker.plan([row], self.files, self.mapping)
        self.files["dev-vcs/p/Manifest"] = b"DIST a 1\n"
        with self.assertRaises(ValueError):
            worker.plan([self.row], self.files, self.mapping)

    def test_partial_never_emits_rows(self):
        with tempfile.TemporaryDirectory() as tmp, worker.ThreadPoolExecutor(1) as pool:
            root = Path(tmp)
            with patch.object(
                worker,
                "archive",
                side_effect=[
                    {"file": "a", "sha256": "ok"},
                    {"file": "b", "errors": ["missing"]},
                ],
            ):
                result = worker.recover(
                    root, root, pool, [self.row], {}, self.files, self.mapping
                )
            self.assertEqual(result, 1)
            self.assertFalse((root / self.row["cpv"]).exists())
            self.assertEqual(pq.read_table(root / "sources.parquet").num_rows, 0)
            self.assertEqual(
                json.loads((root / "report.json").read_text())[0]["status"], "partial"
            )

    @unittest.skipUnless(
        os.getenv("BUILD_SOURCES_OUT"), "set BUILD_SOURCES_OUT for real staging"
    )
    def test_actual_gap(self):
        out = Path(os.environ["BUILD_SOURCES_OUT"])
        table = pq.read_table(out / "sources.parquet")
        self.assertEqual(table.schema, worker.SCHEMA)
        lines = Path(__file__).with_name("archives.txt").read_text().splitlines()
        expected = [
            (cpv, name) for cpv, *names in map(str.split, lines) for name in names
        ]
        self.assertEqual(len(lines), 37)
        self.assertEqual(len(expected), 47)
        self.assertEqual(len({name for _, name in expected}), 46)
        self.assertEqual([(r["cpv"], r["file"]) for r in table.to_pylist()], expected)
        for row in table.to_pylist():
            dest = out / row["cpv"]
            record = json.loads((dest / "recipe.json").read_text())
            (config,) = record["configurations"]
            self.assertEqual(config["tree_commit"], worker.TREE)
            self.assertIn(row, record["archives"])
            for path, digest in record["files"].items():
                self.assertEqual(
                    worker.sha((dest / "tree" / path).read_bytes()), digest
                )
            manifest = (dest / "tree" / config["cp"] / "Manifest").read_text()
            name = row["file"]
            (entry,) = [
                s.split()
                for s in manifest.splitlines()
                if s.startswith(f"DIST {name} ")
            ]
            archive = dest / "build/distfiles" / name
            self.assertEqual(archive.stat().st_size, int(entry[2]))
            for algorithm, digest in [
                ("sha256", row["sha256"]),
                *zip(entry[3::2], entry[4::2]),
            ]:
                with archive.open("rb") as stream:
                    self.assertEqual(
                        hashlib.file_digest(stream, algorithm.lower()).hexdigest(),
                        digest,
                    )


if __name__ == "__main__":
    unittest.main()
