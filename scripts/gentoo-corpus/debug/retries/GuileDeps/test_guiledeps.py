"""Offline plan tests. Optionally check all joins with GUILE_INDEXES and PyArrow."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import evidence
from retry import HERE, LOCK, PACKAGES, binary, check


class GuileDeps(unittest.TestCase):
    def test_plan(self):
        common = {"dev-scheme/guile-3.0.11-r1", "dev-libs/boehm-gc-8.2.12",
                  "dev-libs/libatomic_ops-7.10.0"}
        self.assertEqual(len(PACKAGES), 5)
        deps = [set(row["dependencies"]) for row in PACKAGES.values()]
        self.assertEqual(set.intersection(*deps), common)
        self.assertEqual(set.union(*deps), set(LOCK["objects"]))
        for cpv, recipe in PACKAGES.items():
            self.assertEqual(cpv, recipe["archive"]["cpv"])
            self.assertEqual(Path(recipe["ebuild"]).stem, cpv.split("/")[1])
        for script in ("run.sh", "guest.sh"):
            subprocess.run(["bash", "-n", HERE / script], check=True)

    def test_offline_corruption(self):
        with tempfile.TemporaryDirectory() as tmp:
            dep = next(iter(LOCK["objects"].values()))
            (Path(tmp) / dep["sha256"]).write_bytes(b"corrupt")
            with patch("subprocess.run", side_effect=AssertionError):
                with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                    binary(Path(tmp), dep, False)

    def test_archives_and_no_links(self):
        cpv = "dev-scheme/guile-lib-0.2.8.1"
        row = PACKAGES[cpv]
        archive = Path(row["archive"]["file"]).name
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "records/links-bfd").mkdir(parents=True)
            (root / "status").write_text("0")
            flags = dict(CFLAGS=evidence.gate.DEFAULT, CXXFLAGS=evidence.gate.DEFAULT,
                         LDFLAGS=evidence.gate.LDFLAGS, USE=row["use"], A=archive)
            (root / "effective.json").write_text(json.dumps(flags))
            packages = {**LOCK["base"], "app-eselect/eselect-guile-20250224": None}
            packages.update({k: LOCK["objects"][k]["md5"] for k in row["dependencies"]})
            installed = [dict(cpv=k, BINPKGMD5=v) for k, v in packages.items()]
            (root / "records/installed.json").write_text(json.dumps(dict(target=cpv, packages=installed)))
            (root / "archives").write_text(archive)
            with self.assertRaisesRegex(ValueError, "missing GNU link records"):
                evidence.verify(cpv, root)
            probe = dict(cwd=f"/var/tmp/portage/{cpv}/work", output="conftest", flavor="bfd", exit=0)
            (root / "records/links-bfd/probe.json").write_text(json.dumps(probe))
            self.assertEqual(evidence.verify(cpv, root)["status"], "compiled without package links")
            (root / "archives").write_text(archive + " extra")
            with self.assertRaisesRegex(ValueError, "unexpected A"):
                evidence.verify(cpv, root)

    def test_producer(self):
        for flags, valid in [("-g -O0", True), ("-g -O0 -O2", False), ("-O0 -g0", False)]:
            output = ("[ 1] .debug_info PROGBITS 0000 0000 0040\n"
                      f"(DW_TAG_compile_unit)\n DW_AT_producer : GNU C23 {flags}\n")
            result = subprocess.CompletedProcess([], 0, output.encode(), b"")
            with patch("subprocess.run", return_value=result):
                if valid:
                    self.assertEqual(evidence.gate.dwarf("fixture.o")[0], 64)
                else:
                    with self.assertRaisesRegex(ValueError, "non-debug"):
                        evidence.gate.dwarf("fixture.o")

    @unittest.skipUnless(os.getenv("GUILE_INDEXES"), "set GUILE_INDEXES to verified index directory")
    def test_release(self):
        import pyarrow.parquet as pq

        root = Path(os.environ["GUILE_INDEXES"])
        hashes = {
            "sources": "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79",
            "configurations": "2f86eeb062d831007f9f3ba6cd129f72691986908936dfe891e9d452863756e1",
            "rel-packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
            "rel-runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
            "rel-objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
        }

        def read(name, **kwargs):
            path = root / (name + ".parquet")
            check(path, hashes[name])
            return pq.read_table(path, **kwargs).to_pylist()

        targets = [("cpv", "in", list(PACKAGES))]
        sources = read("sources", filters=targets)
        configs = read("configurations", filters=targets)
        release = read("rel-packages", filters=targets)
        runtime = {(d["cpv"], d["use"], d["sha256"])
                   for row in read("rel-runtime", columns=["dependencies"])
                   for d in row["dependencies"] if d["cpv"] in LOCK["objects"]}
        digests = [dep["sha256"] for dep in LOCK["objects"].values()]
        objects = {r["sha256"]: r for r in read("rel-objects", filters=[("sha256", "in", digests)])}
        for cpv, recipe in PACKAGES.items():
            self.assertEqual([s for s in sources if s["cpv"] == cpv], [recipe["archive"]])
            config, = [c for c in configs if c["cpv"] == cpv]
            self.assertEqual(config["files"], [recipe["archive"]["file"]])
            self.assertEqual(config["ebuild"], "gentoo/" + recipe["ebuild"])
            for field in ("use", "ebuild_sha256"):
                self.assertEqual(config[field], recipe[field])
            package, = [p for p in release if p["cpv"] == cpv]
            deps = dict(json.loads(package["dependencies"]))
            self.assertIn("app-eselect/eselect-guile-20250224", deps)
            if cpv == evidence.GIT:
                self.assertIn("dev-scheme/bytestructures-2.0.2-r100", deps)
            for name, digest in LOCK["base"].items():
                self.assertEqual(deps[name]["BINPKGMD5"], digest)
            for name in recipe["dependencies"]:
                item = LOCK["objects"][name]
                self.assertEqual(deps[name]["BINPKGMD5"], item["md5"])
                self.assertIn((name, deps[name]["USE"], item["sha256"]), runtime)
                for key in ("pack", "offset", "size", "stored_size"):
                    self.assertEqual(item[key], objects[item["sha256"]][key])


if __name__ == "__main__":
    unittest.main()
