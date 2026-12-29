"""Offline tests for the private ownership workflow."""

import hashlib
import json
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import pyarrow as pa
import review_owners as review

TARGET = "app-text/tree-2.2.1-r1"
BASE = "sys-libs/glibc-2.43-r7"
CWD = "/var/tmp/portage/" + TARGET + "/work"
FLAGS = {"LICENSE": "MIT", "RESTRICT": ""}


class Ownership(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        directory = self.root / TARGET.replace("/", "__")
        self.links = directory / "records/links-bfd"
        self.links.mkdir(parents=True)
        (directory / "effective.json").write_text(json.dumps(FLAGS))
        self.inst = {
            "target": TARGET,
            "packages": [dict(cpv=BASE, **FLAGS)],
            "input_owners": {"/usr/lib64/libc.so": BASE},
            "target_elf": [{"output_build_id": "id"}],
        }
        self.rec = {
            "argv0": "ld",
            "args": ["/tmp/cc123456.o"],
            "cwd": CWD,
            "inputs": [
                {"path": "tree.o", "sha256": "a" * 64, "size": 3},
                {
                    "path": "/lib64/libc.so",
                    "real": "/usr/lib64/libc.so",
                    "sha256": "b" * 64,
                    "size": 4,
                },
            ],
            "response_files": [{"path": "./args", "sha256": "c" * 64, "size": 1}],
            "output": "tree",
            "exit": 0,
            "depfile": True,
            "flavor": "bfd",
            "output_build_id": "id",
            "output_kind": "exec",
            "output_size": 5,
            "output_sha256": "d" * 64,
        }
        (self.links / "probe.json").write_text(
            json.dumps(dict(self.rec, output="conftest"))
        )
        raw = json.dumps(self.rec, indent=2).encode()
        self.digest = hashlib.sha256(raw).hexdigest()
        (self.links / "ok.json").write_bytes(raw)

    def scan(self):
        (self.links.parent / "installed.json").write_text(json.dumps(self.inst))
        draft, self.inventory = review.scan(self.root, [TARGET])
        draft.update(snapshot="test", release_matches=["a" * 64, "c" * 64, "e" * 64])
        self.draft = draft
        self.edit = deepcopy(draft)
        self.package = self.edit["packages"][TARGET]
        self.case = self.package["candidates"][self.digest]

    def decide(self):
        self.scan()
        self.case.update(role="shipped", owners_reviewed=True)
        for row in self.edit["owners"].values():
            row.update(
                restrictions_reviewed=True,
                redistributable=True,
                notices_reviewed=True,
                notices=["notices/MIT.txt"],
            )

    def result(self):
        return review.reviewed(self.draft, self.inventory, self.edit)

    def test_draft(self):
        self.scan()
        self.assertFalse(self.package["approved"])
        self.assertEqual(self.package["cp"], "app-text/tree")
        self.assertIn("probe.json", self.package["excluded"])
        self.assertEqual(self.case["suggested_role"], "shipped")
        self.assertIsNone(self.case["role"])
        self.assertEqual(
            self.case["input_owners"],
            {"tree.o": TARGET, "./args": TARGET, "/lib64/libc.so": BASE},
        )
        changed = dict(self.rec, args=["/tmp/ccXXXXXX.o"])
        self.assertEqual(self.case["case_id"], review.dataset.case_id(changed))
        with self.assertRaises(ValueError):
            self.result()

    def test_resolution(self):
        for path, real in [
            ("../../elsewhere", ""),
            ("tree.o", "/opt/external"),
            (CWD.replace("-r1", "-r10") + "/tree.o", ""),
            ("/tmp/cc123456.o", ""),
        ]:
            self.assertIsNone(
                review.resolve({"path": path, "real": real}, CWD, TARGET, {}, {})[0]
            )
        self.inst["input_owners"]["/lib64/libc.so"] = TARGET
        self.scan()
        self.assertIsNone(self.case["input_owners"]["/lib64/libc.so"])
        owner, evidence = review.resolve(
            {"path": "/etc/ld.so.conf"}, CWD, TARGET, {}, {"sys-apps/portage-3": {}}
        )
        self.assertEqual(owner, "sys-apps/portage-3")
        self.assertIn("possible_generators", evidence)

    def test_review(self):
        self.decide()
        result = self.result()
        self.assertEqual(result["release_matches"], ["a" * 64, "c" * 64])
        self.assertEqual(
            result["packages"][TARGET]["approved"][self.digest]["role"], "shipped"
        )
        for field in (
            "notices_reviewed",
            "restrictions_reviewed",
            "redistributable",
            "notices",
        ):
            self.decide()
            self.edit["owners"][BASE][field] = False
            with self.assertRaises(ValueError):
                self.result()
        for field, value in (
            ("owners_reviewed", False),
            ("input_owners", {}),
            ("role", "unknown"),
            ("case_id", "wrong"),
        ):
            self.decide()
            self.case[field] = value
            with self.assertRaises(ValueError):
                self.result()
        self.decide()
        self.edit["snapshot"] = "changed"
        with self.assertRaises(ValueError):
            self.result()

    def test_restricted(self):
        for value in ("fetch", "foo? ( mirror )", "bindist", None):
            self.inst["packages"][0]["RESTRICT"] = value
            self.decide()
            with self.assertRaises(ValueError):
                self.result()

    def test_parquet(self):
        index = self.root / "objects.parquet"
        review.pq.write_table(
            pa.table({"sha256": ["b" * 64, "c" * 64, "c" * 64]}), index
        )
        self.assertEqual(
            review.release_matches(index, {"a" * 64, "c" * 64}), ["c" * 64]
        )


if __name__ == "__main__":
    unittest.main()
