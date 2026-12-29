"""Offline tests for the path auditor, using a miniature merged-/usr base."""

import hashlib
import io
import json
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

import owner_paths as op

CPV = "sys-libs/glibc-2.43-r7"
LIBM = "/usr/lib64/libm.so.6"
RES = "/lib64/libresolv.so"
LINK = {"link": "/lib64", "target": "usr/lib64"}
DATA = b"test bytes"
MD5 = hashlib.md5(DATA, usedforsecurity=False).hexdigest()
SHA = hashlib.sha256(DATA).hexdigest()


def item(path=LIBM, **fields):
    return {"path": path, "sha256": SHA, "size": len(DATA), **fields}


class TestOwners(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.tar = self.root / "base.tar"

    def base(self, extra="", other=""):
        with tarfile.open(self.tar, "w") as archive:

            def add(name, data=None, target=None):
                member = tarfile.TarInfo("." + name)
                if target:
                    member.type = tarfile.SYMTYPE
                    member.linkname = target
                elif data is None:
                    member.type = tarfile.DIRTYPE
                else:
                    member.size = len(data)
                archive.addfile(member, io.BytesIO(data or b""))

            add("/usr")
            add("/usr/lib64")
            add("/lib64", target="usr/lib64")
            add(LIBM, DATA)
            add("/usr/lib64/libresolv.so.2", DATA)
            add("/usr/lib64/libresolv.so", target="../../lib64/libresolv.so.2")
            add("/usr/lib64/lib space", DATA)
            add("/loop", target="/loop")
            vdb = (
                f"obj /lib64/libm.so.6 {MD5} 1\n"
                f"obj /lib64/libresolv.so.2 {MD5} 1\n"
                "sym /usr/lib64/libresolv.so -> ../../lib64/libresolv.so.2 1\n" + extra
            )
            add(f"/var/db/pkg/{CPV}/CONTENTS", vdb.encode())
            if other:
                add("/var/db/pkg/app-test/other-1/CONTENTS", other.encode())
        archive = self.enterContext(tarfile.open(self.tar))
        return op.Base(archive)

    def test_merged_usr_and_linux_slashes(self):
        base = self.base()
        for path in (LIBM, "/" + LIBM, "/usr//lib64/./libm.so.6"):
            row = base.inspect(path, item=item(path, real=LIBM))
            self.assertEqual(row["path"], path)
            self.assertEqual(row["owner"], CPV)
            self.assertEqual(row["claims"][0]["parent_links"], [LINK])
            self.assertEqual(row["base"]["sha256"], SHA)
        probe = base.inspect(LIBM)
        self.assertIsNone(probe["owner"])
        self.assertEqual(probe["base_owner"], CPV)

    def test_relative_symlink_and_physical_parent(self):
        base = self.base()
        chain = [
            LINK,
            {"link": "/usr/lib64/libresolv.so", "target": "../../lib64/libresolv.so.2"},
        ]
        row = base.inspect(RES, item=item(RES, symlinks=chain))
        self.assertEqual(row["owner"], CPV)
        self.assertEqual(row["real"], "/usr/lib64/libresolv.so.2")
        self.assertEqual(row["symlinks"], chain + [LINK])
        path = "../lib64/libm.so.6"
        self.assertEqual(
            base.inspect(path, "/lib64", item(path, symlinks=[LINK]))["owner"], CPV
        )

    def test_missing_and_inconsistent_capture_evidence(self):
        base = self.base()
        for change in (
            {"real": RES},
            {"sha256": "0" * 64},
            {"size": 0},
            {"error": "read"},
            {"symlinks": [LINK]},
            {"sha256": None},
        ):
            self.assertIsNone(base.inspect(LIBM, item=item(**change))["owner"])
        self.assertIsNone(base.inspect(RES, item=item(RES))["owner"])
        for path in (
            "/loop",
            "/../../etc/passwd",
            "/absent/.." + LIBM,
            "/lib64/missing",
        ):
            self.assertTrue(base.inspect(path)["issues"])

    def test_no_hash_only_and_spaces(self):
        path = "/usr/lib64/lib space"
        self.assertIn("no VDB object", self.base().inspect(path)["issues"])
        row = self.base(f"obj {path} {MD5} 1\n").inspect(path, item=item(path))
        self.assertEqual(row["owner"], CPV)
        bad = self.base(f"obj {path} {'0' * 32} 1\n")
        self.assertIn("VDB object digest mismatch", bad.inspect(path)["issues"])

    def test_collisions_even_with_identical_bytes(self):
        for field in ("extra", "other"):
            base = self.base(**{field: f"obj {LIBM} {MD5} 2\n"})
            row = base.inspect(LIBM, item=item())
            self.assertIsNone(row["owner"])
            self.assertEqual(len(row["claims"]), 2)
            self.assertIn("VDB path collision", row["issues"])
        base = self.base(other=f"sym {RES} -> different 1\n")
        self.assertIn("ambiguous or inconsistent VDB link", base.inspect(RES)["issues"])

    def test_response_collision_invalidates_earlier_record(self):
        base = self.base()
        paths = [self.root / name for name in ("one", "two")]
        paths[0].write_text(json.dumps({"cwd": "/", "inputs": [item()]}))
        paths[1].write_text(
            json.dumps(
                {
                    "cwd": "/",
                    "inputs": [],
                    "response_files": [item("/" + LIBM, sha256="0" * 64)],
                }
            )
        )
        rows = op.audit(base, paths)
        self.assertEqual([r["field"] for r in rows], ["inputs", "response_files"])
        for row in rows:
            self.assertIsNone(row["owner"])
            self.assertIn("capture path collision", row["issues"])

    def test_local_owners_are_cross_checks_only(self):
        base = self.base()
        path = self.root / "capture"
        path.write_text(json.dumps({"cwd": "/", "inputs": [item()]}))
        self.assertEqual(op.audit(base, [path], {})[0]["owner"], CPV)
        conflict = op.audit(base, [path], {LIBM: CPV, "/lib64/libm.so.6": "other"})[0]
        self.assertIsNone(conflict["owner"])
        self.assertIn("installed owner conflict", conflict["issues"])

    def test_cli_rejects_unpinned_tar(self):
        self.base()
        result = subprocess.run(
            [sys.executable, op.__file__, "--base-tar", self.tar, "--path", LIBM],
            check=False,
            capture_output=True,
        )
        self.assertEqual(result.returncode, 2)
        self.assertIn(b"wrong base tar SHA-256", result.stderr)
        self.assertFalse(result.stdout)


if __name__ == "__main__":
    unittest.main()
