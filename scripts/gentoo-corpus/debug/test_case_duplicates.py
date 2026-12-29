"""Offline cases for the duplicate audit, including genuine canonical collisions."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import pyarrow as pa
import pyarrow.parquet as pq

import case_duplicates as audit


def record(a="AAAAAA", b="BBBBBB"):
    paths = [f"/tmp/cc{name}.o" for name in (a, b)]
    return dict(argv0="ld", args=paths, cwd="/work", exit=0, env={"LD_RUN_PATH": "/lib"},
                inputs=[dict(path=p, sha256=s * 64) for p, s in zip(paths, "ab")])


class Duplicates(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def capture(self, name, *records):
        root = self.root / name
        links = root / "records/links-bfd"
        links.mkdir(parents=True)
        for i, row in enumerate(records):
            (links / f"{i}.json").write_text(json.dumps(row))
        return root

    def index(self, *records):
        path = self.root / "invocations.parquet"
        rows = [dict(r, case_id=r.get("case_id", audit.dataset.case_id(r)),
                     env=json.dumps(r["env"]),
                     inputs=[dict(i, response_file=False) for i in r["inputs"]])
                for r in records]
        pq.write_table(pa.Table.from_pylist(rows), path)
        return path

    def cli(self, *args):
        return subprocess.run([sys.executable, audit.__file__, *args],
                              capture_output=True, text=True)

    def test_within_and_across(self):
        r = record()
        other = dict(r, inputs=r["inputs"][::-1], seconds=8, exit=1)
        a = self.capture("a", r, other)
        b = self.capture("b", r)
        result = audit.audit([b, a], [self.index(r)])
        self.assertEqual(result, audit.audit([a, b], [self.index(r)]))
        group, = result["duplicates"]
        self.assertTrue(group["within"] and group["across"])
        self.assertEqual(group["classification"], "exact_replay")
        self.assertEqual(group["differences"], ["exit"])
        self.assertEqual(len(group["occurrences"]), 4)

    def test_temp_rename(self):
        a = self.capture("a", record(), record("123456", "654321"))
        result = self.cli("--capture", a)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["counts"]["normalized_replay"], 1)

    def test_swapped_bindings(self):
        swapped = record()
        swapped["args"].reverse()
        self.assertEqual(audit.dataset.case_id(swapped), audit.dataset.case_id(record()))
        a = self.capture("a", record(), swapped)
        result = self.cli("--capture", a)
        self.assertEqual(result.returncode, 1, result.stderr)
        group, = json.loads(result.stdout)["duplicates"]
        self.assertEqual(group["classification"], "differing_inputs")
        self.assertIn("inputs", group["differences"])

    def test_response_role(self):
        r = record()
        r["response_files"] = [r["inputs"].pop()]
        result = audit.audit([self.capture("a", r)], [self.index(record())])
        self.assertEqual(result["counts"]["differing_inputs"], 1)

    def test_path_resolution(self):
        r = record()
        r["inputs"][0].update(real="/other", symlinks=[dict(link="/tmp", target="/lib")])
        result = audit.audit([self.capture("a", r, record())], [])
        self.assertEqual(result["counts"]["differing_inputs"], 1)

    def test_public_digest_conflict(self):
        r = record()
        r["case_id"] = audit.dataset.case_id(r)
        r["inputs"][0]["sha256"] = "f" * 64
        result = self.cli("--index", self.index(record(), r))
        self.assertEqual(result.returncode, 1, result.stderr)
        group, = json.loads(result.stdout)["duplicates"]
        self.assertEqual(group["classification"], "differing_inputs")
        self.assertEqual([row["location"] for row in group["occurrences"]], [1, 2])

    def test_published_and_restored(self):
        r = record()
        changed = dict(r, case_id=audit.dataset.case_id(r), env={"LD_RUN_PATH": "/other"})
        result = audit.audit([self.capture("a", changed)], [self.index(r, changed)])
        self.assertEqual(result["counts"]["published_id_mismatches"], 1)
        self.assertEqual(result["counts"]["exact_replay"], 1)
        self.assertEqual(result["counts"]["differing_inputs"], 1)

    def test_distinct_and_incomplete(self):
        changed = record()
        changed["inputs"][0]["sha256"] = "f" * 64
        self.assertFalse(audit.audit([self.capture("a", record(), changed)], [])["duplicates"])
        del changed["inputs"][0]["sha256"]
        self.assertEqual(self.cli("--capture", self.capture("b", changed)).returncode, 2)
        self.assertEqual(self.cli("--public-root", self.root).returncode, 2)
        path = self.index(record())
        with self.assertRaisesRegex(ValueError, "repeated file"):
            audit.audit([], [path, path])


if __name__ == "__main__":
    unittest.main()
