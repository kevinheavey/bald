"""Offline unit tests. Set RETRY_PLAN_RELEASE for the pinned integration test."""

from io import BytesIO
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

import retry_plan as retry


def metadata(use="a b"):
    return dict(USE=use, SLOT="0", BINPKGMD5="abc", BUILD_TIME="1")


def target(cpv, shipped=1):
    return dict(cpv=cpv, shipped=shipped, seconds=5)


class RetryPlan(unittest.TestCase):
    def test_installed_and_self(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "base.tar"
            with tarfile.open(path, "w") as archive:
                for key, value in metadata().items():
                    header = tarfile.TarInfo(f"./var/db/pkg/dev/base-1/{key}")
                    header.size = len(value)
                    archive.addfile(header, BytesIO(value.encode()))
            base = retry.installed(path)
        snapshot = [["dev/self-1", metadata()], ["dev/base-1", metadata("b a")]]
        self.assertEqual(retry.closure("dev/self-1", snapshot, base), ())
        for field in metadata():
            snapshot[1][1] = dict(metadata(), **{field: "changed"})
            self.assertEqual(len(retry.closure("dev/self-1", snapshot, base)), 1)

    def test_incomplete_snapshot(self):
        row = ["dev/self-1", metadata()]
        for snapshot in ([], [row, row], [["dev/lib-1", metadata()]]):
            with self.assertRaises(ValueError):
                retry.closure(row[0], snapshot, set())

    def test_sources_require_all_files_and_exact_flags(self):
        src = retry.source_index([("dev/lib-1", "a b", ["a", "b"]),
                                  ("dev/lib-1", "a", []), ("dev/lib-2", "a", None)],
                                 [("dev/lib-1", "a"), ("dev/lib-2", "b")])
        self.assertEqual(src, {("dev/lib-1", "a")})
        dep = retry.identity("dev/lib-1", metadata())
        self.assertEqual(retry.evidence(dep, {}, src)["status"], "missing")
        src.add(dep[:2])
        self.assertEqual(retry.evidence(dep, {}, src)["status"], "source-only")
        bins = {dep[:2]: {("other-build", "sha"), ("substitution", "alt")}}
        self.assertEqual(retry.evidence(dep, bins, src)["status"], "alternative")
        bins[dep] = {("dependency", "sha")}
        result = retry.evidence(dep, bins, src)
        self.assertEqual(result["status"], "binary")
        self.assertNotIn(("other-build", "sha"), result["binaries"])

    def test_common_closure_then_shipped_and_blockers(self):
        a, b, c = [retry.identity(name, metadata()) for name in "abc"]
        groups = {(a, c): [target("blocked", 100)], (a,): [target("y"), target("x", 3)],
                  (b,): [target("z", 10)], (a, b): [target("w", 9)], (): [target("base")]}
        bins = {d: {("dependency", "sha")} for d in (a, b)}
        catalog, ranked = retry.cohorts(groups, bins, set())
        self.assertEqual([t["cpv"] for g in ranked for t in g["targets"]],
                         ["base", "x", "y", "z", "w", "blocked"])
        self.assertEqual(catalog[0]["targets"], 4)
        self.assertEqual(ranked[-1]["status"], "blocked")
        self.assertEqual(ranked[-1]["counts"], {"missing": 1, "binary": 1})
        self.assertEqual((catalog, ranked), retry.cohorts(dict(reversed(groups.items())), bins, set()))

    @unittest.skipUnless(os.getenv("RETRY_PLAN_RELEASE"), "requires local release indexes and base")
    def test_pinned_release(self):
        names = {"sci-libs/btf-1.2.6", "sci-libs/ldl-2.2.6-r1", "app-admin/fetchlog-1.6",
                 "app-forensics/yara-x-1.19.0", "unknown/cpv-1"}
        result = retry.plan(Path(os.environ["RETRY_PLAN_RELEASE"]), names)
        self.assertEqual(result["installed"], 304)
        self.assertEqual(result["excluded"], {"app-admin/fetchlog-1.6": "pilot",
                                              "unknown/cpv-1": "unknown release CPV"})
        math, rust = result["cohorts"]
        self.assertEqual((math["status"], math["shipped"]), ("binary", 2))
        dep, = math["dependencies"]
        self.assertEqual(result["dependencies"][dep]["cpv"], "sci-libs/suitesparseconfig-5.4.0")
        self.assertEqual(rust["counts"], {"missing": 3})


if __name__ == "__main__":
    unittest.main()
