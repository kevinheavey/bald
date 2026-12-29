"""Offline publication checks using the validator's real ELF shard fixture."""

import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import publication_plan as pub
import test_validate_shard as fixture

REV = "1" * 40
DEST = "gentoo-debug/recovery-20261230/w001/part-01"
INDEX = "gentoo-debug/older/invocations.parquet"


class PublicationTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        root = base / "part"
        root.mkdir()
        obj = base / "demo.o"
        subprocess.run(["gcc", "-O0", "-g", "-c", "-x", "c", "-", "-o", obj],
                       input=b"int main(void) {return 0;}", check=True)
        fixture.fixture(root, obj.read_bytes())
        (root / "summary.json").write_text(json.dumps(
            dict(packages=1, cases=1, excluded=0, publishable=True)))
        self.args = SimpleNamespace(shard=root, destination=DEST, expected_upstream=REV,
                                    published=None, release_sources=None, release_objects=None,
                                    index_root=None)
        self.review()
        self.entries = {}
        self.remote = {}
        self.index()
        self.enterContext(patch.object(pub, "snapshot", return_value=self.entries))
        self.head = self.enterContext(patch.object(pub, "metadata", return_value={"sha": REV}))
        self.enterContext(patch.object(pub, "fetch",
                                       side_effect=lambda rev, path: io.BytesIO(self.remote[path])))

    def review(self):
        fixture.manifest(self.args.shard)
        self.args.manifest_sha256 = pub.v.file_hash(self.args.shard / "SHA256SUMS")

    def index(self, cpv="other/pkg-1", case="c" * 24):
        base = self.args.shard.parent
        fixture.write_table(base, "other", [dict(cpv=cpv, case_id=case)])
        data = (base / "other.parquet").read_bytes()
        self.remote[INDEX] = data
        self.entries[INDEX] = dict(size=len(data), lfs=dict(sha256=hashlib.sha256(data).hexdigest()))

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            pub.plan(self.args)

    def test_manifest_and_remote_bytes(self):
        result = pub.plan(self.args)
        self.assertEqual(result, pub.plan(self.args))
        self.assertEqual(result["cpvs"], [fixture.CPV])
        self.assertEqual(result["case_ids"], [fixture.CASE])
        self.assertNotIn(str(self.args.shard), json.dumps(result))
        for file in self.args.shard.rglob("*"):
            if file.is_file():
                name = DEST + "/" + file.relative_to(self.args.shard).as_posix()
                self.remote[name] = file.read_bytes()
                self.entries[name] = dict(size=file.stat().st_size)
                self.assertEqual(result["files"][name]["sha256"], pub.v.file_hash(file))
        self.reject("occupied")
        self.args.published, self.args.expected_upstream = REV, None
        self.assertEqual(pub.plan(self.args)["mode"], "verified")
        extra = DEST + "/private"
        self.entries[extra] = {}
        self.reject("file set")
        del self.entries[extra]
        name = DEST + "/SHA256SUMS"
        self.remote[name] = bytes(len(self.remote[name]))
        self.reject("remote digest")
        del self.entries[name]
        self.reject("file set")

    def test_collisions_and_corruption(self):
        self.index(cpv=fixture.CPV)
        self.reject("CPV collision")
        self.index(case=fixture.CASE)
        self.reject("case collision")
        self.remote[INDEX] = bytes(len(self.remote[INDEX]))
        self.reject("bad index digest")
        self.entries.clear()
        self.reject("missing debug indexes")

    def test_head_moves(self):
        self.head.side_effect = [{"sha": REV}, {"sha": "2" * 40}]
        self.reject("upstream main changed")

    def test_paths_and_pins(self):
        self.args.destination = DEST + "/../other"
        self.reject("invalid recovery")
        self.args.destination = DEST
        self.args.expected_upstream = "main"
        self.reject("full dataset commit")
        self.args.expected_upstream = REV
        self.args.manifest_sha256 = "0" * 64
        self.reject("untrusted")
        self.head.assert_not_called()

    def test_debris_even_with_new_checksums(self):
        root = self.args.shard
        for name in ("approval.json", "notices/private.txt", "notices/.env.txt"):
            with self.subTest(name=name):
                (root / name).write_text("private")
                self.review()
                self.reject("unexpected")
                (root / name).unlink()
        self.review()
        (root / ".cache").mkdir()
        self.reject("unexpected directory")
        (root / ".cache").rmdir()
        (root / "link").symlink_to(root / "README.md")
        self.reject("symlink")
        self.head.assert_not_called()

    def test_requires_publishable_summary_and_intact_bytes(self):
        root = self.args.shard
        (root / "summary.json").unlink()
        self.review()
        self.reject("summary required")
        (root / "README.md").write_text("changed")
        self.reject("checksum mismatch")


if __name__ == "__main__":
    unittest.main()
