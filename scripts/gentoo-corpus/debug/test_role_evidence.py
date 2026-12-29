"""Offline tests, with an optional full public index comparison."""

import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import role_evidence as roles


BRL = "app-accessibility/brltty-6.9.1"
LIB = "libbrlttysal.so"
ROOT = f"/var/tmp/portage/{BRL}/work/brltty-6.9.1"
LINK = dict(cpv=BRL, cwd=ROOT + "/Drivers/Speech/Alva", output="../../../lib/" + LIB,
            exit=0, output_kind="dyn")
INTERNAL = dict(LINK, case_id="9dcc93650fb18231db313b31", role="build-internal")
SHIPPED = dict(LINK, case_id="2f431c0614aeb3681c980f5f", role="shipped")
CASE = dict(LINK, case_id="candidate", output=ROOT + "/lib/" + LIB)
WANTED = {BRL: {LIB}}


class RoleEvidence(unittest.TestCase):
    def test_public_collision(self):
        for records in ([INTERNAL, SHIPPED, SHIPPED], [SHIPPED, INTERNAL]):
            index = roles.release_index(records, WANTED)
            row = roles.suggest(CASE, index, {(BRL, LIB): ["install hint"]})
            self.assertEqual(row["reason"], "conflicting-release-roles")
            self.assertIsNone(row["role"])
            self.assertIsNone(row["suggested_role"])
            self.assertEqual([m["case_id"] for m in row["exact"]],
                             [SHIPPED["case_id"], INTERNAL["case_id"]])

    def test_scope_and_status(self):
        index = roles.release_index([dict(SHIPPED, cpv=BRL + "-r1"),
                                     dict(SHIPPED, exit=1), INTERNAL], WANTED)
        self.assertEqual(roles.suggest(CASE, index, {})["suggested_role"], "build-internal")
        row = roles.suggest(dict(CASE, output=LIB), index, {})
        self.assertEqual(row["reason"], "basename-only")
        self.assertEqual(len(row["basename_only"]), 1)
        self.assertIsNone(row["suggested_role"])
        for change in (dict(exit=1), dict(output_kind="exec"), dict(output="/dev/null")):
            self.assertIsNone(roles.suggest(dict(CASE, **change), index, {})["suggested_role"])
        with self.assertRaisesRegex(ValueError, "conflicting release"):
            roles.release_index([SHIPPED, dict(SHIPPED, role="test")], WANTED)

    def test_rules(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Makefile"
            path.write_text(f"# dobin {LIB}\nnewbin other {LIB}\ninstall data /usr/bin/{LIB}\n"
                            f"dolib.so lib/{LIB}\n")
            hints = roles.rules([(BRL, path)], WANTED)
            self.assertEqual([r["line"] for r in hints[BRL, LIB]], [4])
            row = roles.suggest(CASE, roles.release_index([INTERNAL], WANTED), hints)
            self.assertEqual(row["reason"], "install-conflict")
            self.assertIsNone(row["suggested_role"])
            self.assertIsNone(roles.suggest(CASE, {}, hints)["suggested_role"])

    def test_draft_and_pin(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "owners.json"
            package = {"candidates": {"a" * 64: SHIPPED, "b" * 64: SHIPPED}}
            path.write_text(json.dumps({"packages": {BRL: package}}))
            cases = list(roles.candidates(path))
            self.assertEqual([c["capture_sha256"] for c in cases], ["a" * 64, "b" * 64])
            self.assertNotIn("role", cases[0])
            with self.assertRaisesRegex(ValueError, roles.REVISION):
                roles.report(path, path, [])

    @unittest.skipUnless(os.environ.get("ROLE_PUBLIC"), "set ROLE_PUBLIC per role-evidence.md")
    def test_public_files(self):
        root = Path(os.environ["ROLE_PUBLIC"])
        files = [("app-admin/fetchlog-1.6", root / "fetchlog.ebuild"),
                 ("app-admin/genromfs-0.5.7", root / "Makefile")]
        release = root / "release.parquet"
        result = roles.report(root / "pilot.parquet", release, files)
        self.assertEqual(result["debug_sha256"],
                         "3f011e3f5282f39786123eba1e71f1668122cfcfb8cf3bf85bf899e4475d41c2")
        self.assertTrue(result["draft"])
        self.assertNotIn("approved", result)
        self.assertEqual(len(result["cases"]), 2)
        for case, (cid, rid, sha) in zip(result["cases"], [
            ("bb311c99aa2137f9fbe9ab06", "d2c2fec89e27a8941a675170",
             "dcf53cb7d3199a9f63c62602eeafd905d4e4fa47638f97522374eb626488da3b"),
            ("5e7f4d5a755d58cf2caead42", "e8c9d1af399a77a4ff6788a9",
             "25be68e4648b8b2b0886a7cd58e35008b0dec9a321c2df89252bd64d977fba73"),
        ], strict=True):
            self.assertEqual(case["case_id"], cid)
            self.assertEqual([m["case_id"] for m in case["exact"]], [rid])
            self.assertEqual([m["sha256"] for m in case["install_rules"]], [sha])
            self.assertTrue(case["package_name_match"])
            self.assertEqual(case["suggested_role"], "shipped")
            self.assertEqual(case["reason"], "release-and-install")
            self.assertIsNone(case["role"])
        rows = roles.rows(release, roles.COLUMNS + ["role"], WANTED)
        self.assertEqual(roles.release_index(rows, WANTED),
                         roles.release_index([SHIPPED, INTERNAL], WANTED))


if __name__ == "__main__":
    unittest.main()
