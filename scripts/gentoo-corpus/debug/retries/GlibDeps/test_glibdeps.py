"""Offline negative controls and optional joins against the public release tables."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import stage
import verify

WORK = Path(sys.argv.pop()) if len(sys.argv) == 2 and not sys.argv[1].startswith("-") else None
PINS = stage.PINS
CPV = "app-admin/clsync-0.4.5"
GLIB = "dev-libs/glib-2.88.4-r1"


class Controls(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve()
        job = PINS["packages"][CPV]
        self.env = dict(A=job["archive"]["file"], USE=job["use"], CFLAGS="-O0 -g -pipe",
                        CXXFLAGS="-O0 -g -pipe", LDFLAGS=verify.gate.LDFLAGS)
        (root / "archives").write_text(self.env["A"])
        (root / "effective.json").write_text(json.dumps(self.env))
        (root / "status").write_text("0")
        (root / "records").mkdir()
        self.installed = root / "records/installed.json"
        self.installed.write_text(json.dumps(dict(target=CPV, packages=[
            dict(cpv=GLIB, BINPKGMD5=PINS["objects"][GLIB]["md5"])])))

    def test_archive(self):
        self.assertEqual(verify.check_settings(self.root, CPV), self.env)
        (self.root / "archives").write_text(self.env["A"] + " extra.tar")
        with self.assertRaisesRegex(ValueError, "A mismatch"):
            verify.check_settings(self.root, CPV)

    def test_binary_variant(self):
        self.installed.write_text(self.installed.read_text().replace(
            PINS["objects"][GLIB]["md5"], "20c3c2a6ce84533271dfe30d75470e2f"))
        with self.assertRaisesRegex(ValueError, "wrong installed"):
            verify.check_settings(self.root, CPV)

    def test_corrupt_cache(self):
        with self.assertRaisesRegex(ValueError, "wrong sha256"):
            stage.unpack(self.installed, PINS["objects"][GLIB], False)

    def test_empty_capture(self):
        with self.assertRaisesRegex(ValueError, "no successful"):
            verify.verify(self.root, CPV)

    def test_optimized_producer(self):
        text = (b"[ 8] .debug_info PROGBITS 0000 0040 0030\n"
                b"(DW_TAG_compile_unit)\nDW_AT_producer : GNU C17 -O0 -g -O2")
        with patch.object(verify.gate.subprocess, "run") as command:
            command.return_value.stdout = text
            command.return_value.stderr = b""
            with self.assertRaisesRegex(ValueError, "non-debug"):
                verify.gate.dwarf("example.o")

    def test_flags(self):
        self.env["CFLAGS"] += " -O2"
        (self.root / "effective.json").write_text(json.dumps(self.env))
        with self.assertRaisesRegex(ValueError, "CFLAGS"):
            verify.check_settings(self.root, CPV)


@unittest.skipUnless(WORK, "supply public tables and source staging directory")
class Release(unittest.TestCase):
    def test_stage(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "plan"
            stage.prepare(WORK, PINS["packages"], out)
            for cpv, job in PINS["packages"].items():
                seed = out / cpv.replace("/", "__")
                self.assertEqual((seed / "packages").read_text(), cpv + "\n")
                patch_file = seed / "wv2-cmake4.patch"
                if cpv == "app-text/wv2-0.4.2-r4":
                    self.assertEqual(patch_file.read_bytes(), (stage.HERE / patch_file.name).read_bytes())
                else:
                    self.assertFalse(patch_file.exists())
                src = job["archive"]
                stage.check(seed / "distfiles" / src["file"], src["sha256"])
                for name in job["dependencies"]:
                    stage.check(seed / "binpkgs" / (name + ".gpkg.tar"),
                                PINS["objects"][name]["sha256"])
                recipe = json.loads((WORK / "stage" / cpv / "recipe.json").read_text())
                for name, digest in recipe["files"].items():
                    path = out / "tree" / name
                    # Source bundles expand the tree's DIST-only Manifest.
                    if path.name == "Manifest":
                        full = (WORK / "stage" / cpv / "tree" / name).read_text().splitlines()
                        dist = next(line for line in full if line.startswith("DIST " + src["file"] + " "))
                        self.assertIn(dist, path.read_text().splitlines())
                    else:
                        stage.check(path, digest)

    def test_join(self):
        import pyarrow.parquet as pq

        pilot = json.loads(stage.check(WORK / "provenance.json",
            "767ef2d00371c7032a7426f91fdcb400752428d550babb7413a4eeca64f29a44").read_text())
        for name in ("packages.parquet", "objects.parquet"):
            stage.check(WORK / name, pilot["release_files"][name])
        stage.check(WORK / "runtime.parquet",
                    "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff")
        jobs = PINS["packages"]
        packages = pq.read_table(WORK / "packages.parquet",
                                 filters=[("cpv", "in", list(jobs))]).to_pylist()
        self.assertEqual(sorted(p["cpv"] for p in packages), sorted(jobs))
        deps = pq.read_table(WORK / "runtime.parquet", columns=["dependencies"])
        variants = {(d["cpv"], d["sha256"], d["use"])
                    for row in deps.to_pylist() for d in row["dependencies"]}
        for p in packages:
            cpv = p["cpv"]
            job = jobs[cpv]
            recipe = json.loads((WORK / "stage" / cpv / "recipe.json").read_text())
            self.assertEqual(recipe["archives"], [job["archive"]])
            self.assertEqual(p["use"], job["use"])
            self.assertEqual(p["tree_commit"], pilot["tree"])
            release = dict(json.loads(p["dependencies"]))
            for name in job["dependencies"]:
                obj = PINS["objects"][name]
                self.assertEqual(release[name]["BINPKGMD5"], obj["md5"])
                self.assertIn((name, obj["sha256"], release[name]["USE"]), variants)
        objects = [*PINS["objects"].values(), PINS["base"]]
        rows = pq.read_table(WORK / "objects.parquet", columns=list(PINS["base"]),
                             filters=[("sha256", "in", [o["sha256"] for o in objects])])
        for obj in objects:
            self.assertIn({k: obj[k] for k in PINS["base"]}, rows.to_pylist())


if __name__ == "__main__":
    unittest.main()
