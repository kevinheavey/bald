"""Offline extraction checks. Set W36_CARES_CACHE and W36_CARES_INDEX for the public runs."""

import json
import os
import shutil
import sys
import tarfile
import tempfile
import unittest
from argparse import Namespace
from collections import Counter
from pathlib import Path

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import case_duplicates
import review_metadata
import review_notices
from base_evidence import sha

import bind36
import cares_installed as installed
import cares_sources as sources
import extract_cares as extract
from cares_installed import ARCHIVE, CASE, CPV, LIB, REAL, SHARED

CACHE = os.getenv("W36_CARES_CACHE")
INDEX = os.getenv("W36_CARES_INDEX")


class Local(unittest.TestCase):
    def test_range_header_boundaries_and_payload(self):
        content = b"fixture data"
        digest = sha(content)
        frame = zstandard.compress(content)
        obj = dict(offset=8704, sha256=digest, stored_size=len(frame), size=len(content))
        header = tarfile.TarInfo(digest + ".zst")
        header.size = len(frame)
        data = header.tobuf() + frame
        self.assertEqual(installed.frame(data, 8192, obj), content)
        for change in [
            dict(offset=8703),
            dict(offset=8705),
            dict(size=20),
            dict(stored_size=len(frame) - 1),
            dict(sha256="0" * 64),
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                installed.frame(data, 8192, dict(obj, **change))
        header.type = tarfile.SYMTYPE
        with self.assertRaisesRegex(ValueError, "member"):
            installed.frame(header.tobuf() + frame, 8192, obj)
        header.type = tarfile.REGTYPE
        header.size = len(frame) - 1
        with self.assertRaisesRegex(ValueError, "truncated"):
            installed.frame(header.tobuf() + frame[:-1], 8192, dict(obj, stored_size=header.size))

    def test_multiple_comments_and_offsets(self):
        data = b"/* BSD license */\n/* Copyright 2022 */\nint i;\n/* author: X */"
        spans = sources.excerpts("test.c", data)
        self.assertEqual(
            [data[a:b] for a, b in spans],
            [b"/* BSD license */", b"/* Copyright 2022 */", b"/* author: X */"],
        )

    def test_existing_pool_and_changed_manifest(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            with self.assertRaisesRegex(ValueError, "fresh"):
                extract.extract(root, root)
            (root / "pilot").mkdir()
            (root / "pilot/SHA256SUMS").write_text("not a release")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                extract.extract(root, root / "out")
            self.assertEqual([p.name for p in root.iterdir()], ["pilot"])


@unittest.skipUnless(CACHE, "set W36_CARES_CACHE to the verified fetch.sh cache")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root, cls.cache = Path(tmp.name), Path(CACHE)
        cls.pool = cls.root / "review"
        cls.digest = extract.extract(cls.cache, cls.pool, Path(INDEX) if INDEX else None)
        cls.report = bind36.recovered(cls.pool)
        cls.attribution = json.loads((cls.pool / "attribution.json").read_bytes())
        cls.refs = json.loads((cls.pool / "references.json").read_bytes())

    def test_private_report_and_role(self):
        r = self.report
        self.assertEqual(self.digest, bind36.EVIDENCE)
        self.assertEqual(self.pool.stat().st_mode & 0o077, 0)
        self.assertTrue(r["review_required"])
        self.assertEqual(r["packages"], {})
        self.assertEqual(set(r["owners"]), {CPV})
        self.assertIs(r["owners"][CPV]["redistributable"], False)
        self.assertEqual(r["source_index_rows"], dict(sources=0, configurations=0, variants=0))
        self.assertEqual(r["pilot"]["matches"], 0)
        self.assertEqual(r["pilot"]["inputs"], 38)
        self.assertEqual(r["target"]["case_id"], CASE)
        self.assertEqual(r["target"]["installed_path"], REAL)
        base, target = r["installed"], r["target"]["build"]
        self.assertEqual(base["flags"]["BUILD_TIME"], "1793553515")
        self.assertEqual(target["flags"]["BUILD_TIME"], "1797420032")
        self.assertEqual(base["metadata"]["RDEPEND"], ">=sys-libs/glibc-2.43-r4")
        self.assertEqual(target["metadata"]["RDEPEND"], ">=sys-libs/glibc-2.43-r7")
        self.assertEqual(base["repo_revisions"], {})
        self.assertEqual(target["repo_revisions"], {"gentoo": r["tree"]})
        self.assertEqual(base["library"]["sha256"], SHARED)
        self.assertEqual(base["library"]["size"], 256040)
        self.assertEqual(base["library"]["exports"], 311)
        self.assertEqual(base["installed_entries"], 165)
        self.assertEqual([entry["line"] for entry in base["library_claims"]], [175, 174, 12])
        self.assertEqual(target["matching_allocated_sections"], 29)
        self.assertEqual(target["library"]["build_id"], target["pre_install"]["build_id"])
        self.assertNotEqual(base["library"]["build_id"], target["library"]["build_id"])
        self.assertEqual(
            len({x["sha256"] for x in (base["library"], target["library"], target["pre_install"])}),
            3,
        )
        self.assertEqual(base["ebuild_sha256"], target["ebuild_sha256"])
        self.assertNotEqual(base["build_environment_sha256"], target["build_environment_sha256"])
        self.assertEqual(r["signature"]["primary"], sources.PRIMARY)
        self.assertEqual(r["signature"]["signing_subkey"], sources.SIGNER)

    def test_occurrences(self):
        refs = self.refs["release"]
        self.assertEqual(len(refs), 812)
        self.assertEqual(len({r["cpv"] for r in refs}), 34)
        self.assertEqual(sum(r["exit"] != 0 for r in refs), 1)
        self.assertEqual(
            Counter(r["role"] for r in refs),
            {"configure-probe": 21, "test": 125, "shipped": 131, "build-internal": 535},
        )
        self.assertEqual(Counter(r["origin"] for r in refs), {"test-build": 568, "full-build": 244})
        self.assertEqual(
            Counter(r["path"] for r in refs),
            {
                LIB: 642,
                LIB + ".2": 169,
                "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libcares.so": 1,
            },
        )
        self.assertEqual(sum(r["path"] in r["arguments"] for r in refs), 535)
        self.assertEqual(sum("-lcares" in r["arguments"] for r in refs), 108)
        self.assertEqual(sum(not r["arguments"] and r["base_curl"] for r in refs), 169)
        self.assertEqual(len(self.refs["build_local"]), 7)
        self.assertEqual(len(self.refs["observed"]), 14)
        self.assertEqual(len(self.report["aliases"]), 5)
        self.assertEqual(
            {r["sha256"] for r in self.refs["build_local"]},
            {self.report["target"]["build"]["pre_install"]["sha256"]},
        )

    def test_archive_byte_spans_and_object_provenance(self):
        a = self.attribution
        self.assertEqual(len(a["release_objects"]), 91)
        self.assertEqual(len(a["installed_files"]["matched"]), 159)
        self.assertEqual(len(a["installed_files"]["generated"]), 3)
        self.assertEqual(len(a["notices"]), 300)
        self.assertEqual(sum(len(r["excerpts"]) for r in a["notices"].values()), 309)
        self.assertEqual(len(self.report["owners"][CPV]["upstream"]), 81)
        with tarfile.open(self.cache / "distfiles" / ARCHIVE) as archive:
            for name, info in a["notices"].items():
                original = archive.extractfile(installed.PF + "/" + name).read()
                self.assertEqual(info["member_sha256"], sha(original))
                for block in info["excerpts"]:
                    self.assertEqual(
                        (self.pool / block["path"]).read_bytes(),
                        original[block["start"] : block["end"]],
                    )
        for name, obj in a["release_objects"].items():
            self.assertEqual(Path(name).name, obj["stt_file"])
            self.assertEqual(obj["source_sha256"], a["notices"][name]["member_sha256"])
        self.assertEqual(
            a["release_objects"]["src/lib/ares_sysconfig_mac.c"]["defined_functions"], []
        )
        self.assertIn(
            "ares_sortaddrinfo",
            a["release_objects"]["src/lib/ares_sortaddrinfo.c"]["defined_functions"],
        )

    def test_cannot_swap_archive_or_public_source_row(self):
        archive = self.cache / "distfiles" / ARCHIVE
        root = self.root / "fake-cache"
        dist = root / "distfiles"
        dist.mkdir(parents=True)
        (root / "tree").symlink_to(self.cache / "tree", target_is_directory=True)
        (dist / ARCHIVE).write_bytes(archive.read_bytes()[:-1])
        with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
            sources.distfile(root, {}, {}, {})
        changed = dict(self.report["archive"], sha256="0" * 64)
        with self.assertRaisesRegex(ValueError, "source row"):
            sources.distfile(self.cache, changed, {}, {})

    def test_real_reviewers_without_capture_decisions(self):
        recipe = self.pool / "base-recipes.json"
        rows = review_metadata.pool(b"[]", [(self.report["artifacts"][recipe.name], recipe)], {CPV})
        errors = []
        review_metadata.archives(
            CPV,
            rows[CPV]["archives"],
            {},
            "https://huggingface.co/",
            self.cache / "distfiles",
            errors,
        )
        self.assertFalse(errors)
        self.assertEqual(rows[CPV]["flags"]["RESTRICT"], "test")
        target = "test/unselected-1"
        dummy = self.root / "recipes.json"
        dummy.write_text(
            json.dumps([dict(cpv=target, effective={"LICENSE": "MIT", "RESTRICT": ""})])
        )
        result = review_notices.review(
            Namespace(
                recipes=dummy,
                base_recipes=recipe,
                evidence=self.pool / "evidence.json",
                sources=self.pool,
                captures=self.root,
                public_part=None,
                out=self.root / "notices",
            )
        )
        self.assertTrue(result["review_required"])
        self.assertFalse(result["owners"][CPV]["redistributable"])
        self.assertTrue(result["issues"])
        self.assertTrue(all(target in issue for issue in result["issues"]))
        self.assertNotIn(CPV, result["uncovered"])
        notice = (self.root / "notices/notices/net-dns__c-ares-1.34.9.txt").read_bytes()
        for excerpt in (
            b"Massachusetts Institute of Technology",
            b"BSD-3-Clause",
            b"WIDE Project",
            b"Redistributions in binary form",
            b"Android Open Source Project",
            b"Selivanov",
            b"Chehade",
            b"Internet Software Consortium",
            b"Paul Vixie",
            b"public domain code snippets",
            b"APPLE_LICENSE_HEADER_END",
            b"ARES_COPYRIGHT",
        ):
            self.assertIn(excerpt, notice)
        self.assertTrue(any("APSL-2" in msg for msg in result["warnings"]))

    def test_corrupt_review_pool_and_signature(self):
        altered = self.root / "altered"
        shutil.copytree(self.pool, altered)
        item = self.report["owners"][CPV]["upstream"][0]
        (altered / item["path"]).write_text("edited notice")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            bind36.recovered(altered)
        (altered / "base-recipes.json").write_text("[]")
        with self.assertRaisesRegex(ValueError, "base-recipes"):
            bind36.recovered(altered)
        shutil.copytree(self.cache / "distfiles", self.root / "dist")
        (self.root / "dist" / ARCHIVE).write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "signature"):
            sources.signature(self.root / "dist")

    @unittest.skipUnless(INDEX, "set W36_CARES_INDEX to the corpus revision directory")
    def test_every_debug_index(self):
        data = (self.pool / "debug-references.json").read_bytes()
        self.assertEqual(
            sha(data), "46bc81ff91546fb76c3b09667b8468a444dbb30216c95b44c5b7cae0757fe678"
        )
        audit = json.loads(data)
        self.assertEqual(audit["debug_index_manifest_sha256"], case_duplicates.DEBUG)
        self.assertEqual(audit["indexes"], 399)
        self.assertEqual((audit["owner"], audit["sha256"]), (CPV, SHARED))
        uses = audit["uses"]
        self.assertEqual(len(uses), 89)
        self.assertEqual(len({r["case_id"] for r in uses}), 89)
        self.assertEqual(len({r["cpv"] for r in uses}), 42)
        self.assertEqual(len({r["part"] for r in uses}), 20)
        self.assertEqual(sum(r["case_id"] == r["recomputed"] for r in uses), 18)
        self.assertEqual(sum(r["base_curl"] for r in uses), 84)
        self.assertTrue(all(r["exit"] == 0 and r["origin"] == "debug-build" for r in uses))
        self.assertEqual(Counter(r["role"] for r in uses), {"build-internal": 87, "test": 2})
        counts = Counter(r["path"] for r in uses)
        # Read the published Parquet rows independently to check every position.
        for part in {r["part"] for r in uses}:
            path = Path(INDEX) / part / "invocations.parquet"
            rows = {r["case_id"]: r for r in case_duplicates.rows(path)}
            for use in uses:
                if use["part"] == part:
                    item = rows[use["case_id"]]["inputs"][use["index"]]
                    self.assertEqual((item["sha256"], item["path"]), (SHARED, use["path"]))
        self.assertEqual(counts[LIB + ".2"], 86)
        self.assertEqual(counts["/usr/lib64///libcares.so.2"], 1)
        self.assertEqual(counts["/usr/lib64////libcares.so.2"], 1)


if __name__ == "__main__":
    unittest.main()
