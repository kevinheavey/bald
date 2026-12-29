"""Run with python3 scripts/gentoo-corpus/debug/test_queue_plan.py."""

from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import plan


def package(version, **updates):
    return dict({"cpv": f"dev-libs/sample-{version}", "cp": "dev-libs/sample",
                 "links": 1, "shipped": 1, "seconds": "2.50", "bytes": 500,
                 "files": 1, "license": "MIT", "restrict": "", "tree_commit": plan.TREE}, **updates)


class QueueTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "run"

    def cli(self, action, *args, fail=False):
        result = subprocess.run([sys.executable, plan.__file__, action, "--out", self.out, *args],
                                capture_output=True, text=True)
        if fail:
            self.assertEqual(result.returncode, 2, result)
            return result.stderr
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def create(self, rows, workers=1, fail=False):
        path = self.root / "input.csv"
        with path.open("w", newline="") as output:
            writer = csv.DictWriter(output, plan.FIELDS)
            writer.writeheader()
            writer.writerows(rows)
        return self.cli("plan", "--csv", path, "--workers", str(workers), fail=fail)

    def rows(self, name):
        with (self.out / f"{name}.csv").open() as stream:
            return [r["cpv"] for r in csv.DictReader(stream)]

    def test_partition_priority_and_reproducibility(self):
        rows = [package("1", shipped=0, links=500), package("2", restrict="test"),
                package("2-r1", links=5, shipped=4), package("3_p1", seconds="1"),
                package("4", files="", bytes="", tree_commit=""), package("5", restrict="fetch mirror"),
                package("6", restrict="bindist", files=0), package("7", license="")]
        manifest = self.create(rows, 2)
        self.assertEqual(manifest["counts"], {"ready": 4, "source-gaps": 1, "restricted": 3})
        self.assertEqual(self.rows("w001"), [rows[i]["cpv"] for i in (2, 0)])
        self.assertEqual(self.rows("w002"), [rows[i]["cpv"] for i in (3, 1)])
        self.assertEqual(self.rows("source-gaps"), [rows[4]["cpv"]])
        self.assertCountEqual(self.rows("restricted"), [r["cpv"] for r in rows[5:]])
        self.out = self.root / "reverse"
        self.assertEqual(manifest, self.create(reversed(rows), 2))

    def test_invalid_inputs_do_not_publish(self):
        for row in (package("bad"), package("1", cp="x/y"), package("2", seconds="nan"),
                    package("2", shipped=2), package("2", bytes=-1), package("2", tree_commit="a"*40),
                    package("1")):
            self.create([package("1"), row], fail=True)
            self.assertFalse(self.out.exists())
        self.create([], workers=0, fail=True)
        self.create([], workers=2)
        self.assertEqual(self.rows("w002"), [])
        self.assertIsNone(self.cli("claim", "--worker", "w002"))

    def test_atomic_claim_recovery_and_retry(self):
        self.create([package("1"), package("2")], workers=2)
        worker = ("--worker", "w001")
        with ThreadPoolExecutor(2) as pool:
            results = list(pool.map(lambda _: subprocess.run(
                [sys.executable, plan.__file__, "claim", "--out", self.out, *worker],
                capture_output=True, text=True), range(2)))
        self.assertEqual(sorted(r.returncode for r in results), [0, 2])
        first = json.loads(next(r.stdout for r in results if r.returncode == 0))
        self.create([], fail=True)
        self.assertEqual(self.cli("resume", *worker), first)
        self.assertEqual(first["revision"], plan.REVISION)
        claim = ("--cpv", first["cpv"], "--attempt", "1")
        self.cli("completed", "--worker", "w002", *claim, fail=True)
        self.cli("failed", *worker, *claim)
        self.assertIsNone(self.cli("claim", *worker))
        self.assertEqual(self.cli("status", *worker)[0]["state"], "failed")
        self.cli("retry", *worker, *claim)
        self.assertEqual(self.cli("claim", *worker), dict(first, attempt=2))
        self.cli("completed", *worker, *claim, fail=True)
        latest = (*claim[:-1], "2")
        self.cli("completed", *worker, *latest)
        self.cli("retry", *worker, *latest, fail=True)
        self.assertIsNone(self.cli("claim", *worker))
        self.assertIsNone(self.cli("resume", *worker))

    def test_retry_order_and_manifest_guard(self):
        self.create([package(i) for i in (1, 2, 3)])
        worker = ("--worker", "w001")
        for i in (1, 2):
            self.assertEqual(self.cli("claim", *worker)["cpv"], package(i)["cpv"])
            self.cli("failed", *worker, "--cpv", package(i)["cpv"], "--attempt", "1")
        for i in (2, 1):
            self.cli("retry", *worker, "--cpv", package(i)["cpv"], "--attempt", "1")
        self.assertEqual(self.cli("claim", *worker)["cpv"], package(3)["cpv"])
        self.cli("completed", *worker, "--cpv", package(3)["cpv"], "--attempt", "1")
        self.assertEqual(self.cli("claim", *worker)["cpv"], package(1)["cpv"])
        manifest = self.out / "manifest.json"
        manifest.write_bytes(manifest.read_bytes() + b" ")
        self.assertIn("manifest", self.cli("resume", *worker, fail=True))


if __name__ == "__main__":
    unittest.main()
