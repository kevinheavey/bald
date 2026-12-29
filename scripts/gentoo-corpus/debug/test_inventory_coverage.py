"""Small offline Parquet fixtures for inventory.py."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import duckdb

import inventory


class Coverage(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.out = self.root / "result"
        self.paths = [self.root / name for name in (
            "invocations.parquet", "sources.parquet", "configurations.parquet",
            "gentoo-debug/pilot/invocations.parquet",
            "gentoo-debug/wave/w001/part-01/invocations.parquet",
        )]
        with duckdb.connect() as db:
            def fixture(index, query):
                path = self.paths[index]
                path.parent.mkdir(parents=True, exist_ok=True)
                db.sql(query).write_parquet(str(path))

            fixture(1, "SELECT 'cat/b-2' AS cpv, 'b.tar' AS file")
            fixture(2, "SELECT 'cat/b-2' AS cpv, ['b.tar'] AS files")
            db.sql("CREATE TABLE links(cpv VARCHAR, case_id VARCHAR, role VARCHAR, "
                   "cwd VARCHAR, output VARCHAR, exit INTEGER)")
            db.sql("""INSERT INTO links VALUES
                ('cat/b-2', 'x', 'configure-probe', '/', 'probe', 0),
                ('cat/a-1', 'y', 'shipped', '/work', 'app', 0),
                ('cat/a-1', 'y', 'shipped', '/work', 'app', 0),
                ('cat/a-1', 'z', 'shipped', '/work', 'app', 0),
                ('cat/a-1', 'r', 'shipped', '/work', 'probe', 0),
                ('cat/a-1', 's', 'shipped', '/work', 'other', 0),
                ('cat/a-2', 'v', 'shipped', '/work', 'app', 0)""")
            fixture(0, "FROM links")
            db.sql("DELETE FROM links")
            db.sql("""INSERT INTO links VALUES
                ('cat/a-1', 'd', 'shipped', '/', '/work/./app', 0),
                ('cat/a-1', 'p', 'configure-probe', '/work', 'probe', 0),
                ('cat/a-1', 'u', 'build-internal', '/work', 'other', 0),
                ('cat/b-1', 'f', 'shipped', '/', 'probe', 0)""")
            fixture(3, "FROM links")
            fixture(4, "FROM links WHERE case_id = 'd'")

    def test_exact_gap_and_matches(self):
        report = inventory.inventory(self.paths, self.out, "a", "b")
        self.assertEqual(report["debug_only"], ["cat/b-1"])
        self.assertEqual(report["gap_sources"], {"indexed": 1, "unindexed": 1})
        self.assertEqual(report["matched_roles"]["roles"], {"shipped": 1})
        self.assertEqual(report["shipped_path_candidates"], 2)
        self.assertEqual(report["shipped_gap"], 4)
        self.assertEqual(report["duplicates"]["multi_shard_cpvs"], 1)
        self.assertEqual(report["duplicates"]["debug_cases"], 1)
        self.assertEqual(report["duplicates"]["release_cases"], 1)
        self.assertEqual((self.out / "gap.txt").read_text(), "cat/a-2\ncat/b-2\n")
        queue = (self.out / "queue.jsonl").read_text().splitlines()
        self.assertEqual([json.loads(line)["cpv"] for line in queue], ["cat/a-2", "cat/b-2"])
        before = {p: p.read_bytes() for p in self.out.iterdir()}
        inventory.inventory(self.paths[:3] + self.paths[3:][::-1], self.out, "a", "b")
        self.assertEqual(before, {p: p.read_bytes() for p in self.out.iterdir()})

    def test_pagination(self):
        def download(url, path):
            page = 2 if "cursor" in url else 1
            path.write_text(json.dumps([page]))
            return "" if page == 2 else f'<{url}&cursor=2>; rel="next"'

        with patch.object(inventory, "download", download):
            self.assertEqual(list(inventory.tree("r", "a", "/gentoo-debug")), [1, 2])

    def test_offline_checks_digest(self):
        entry = dict(path="invocations.parquet", size=self.paths[0].stat().st_size,
                     lfs={"oid": "0" * 64})
        with patch.object(inventory, "download", side_effect=AssertionError):
            with self.assertRaisesRegex(ValueError, "corrupt"):
                inventory.fetch(self.root, "", "", entry, True)

    def test_reject_moving_revision(self):
        with self.assertRaises(argparse.ArgumentTypeError):
            inventory.pin("main")


if __name__ == "__main__":
    unittest.main()
