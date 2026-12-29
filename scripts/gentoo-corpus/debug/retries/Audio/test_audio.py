"""Offline tests against the coordinator's public indexes and Source stage."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

import pyarrow.parquet as pq

import retry


class Evidence(unittest.TestCase):
    def test_release(self):
        hashes = {
            "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
            "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
            "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
        }
        packages = retry.LOCK["packages"]
        binaries = retry.LOCK["objects"]
        donor = "app-emulation/faudio-26.11"

        def rows(name, key, values):
            path = release / (name + ".parquet")
            retry.check(path, hashes[name])
            table = pq.read_table(path, filters=[(key, "in", list(values))])
            return {row[key]: row for row in table.to_pylist()}

        builds = rows("packages", "cpv", packages)
        runtime = rows("runtime", "cpv", [*packages, donor])
        objects = rows("objects", "sha256", [d["sha256"] for d in binaries.values()])
        for cpv, recipe in packages.items():
            with self.subTest(cpv=cpv):
                source = json.loads((stage / cpv / "recipe.json").read_text())
                self.assertEqual(source["files"], recipe["files"])
                self.assertEqual(source["archives"], [recipe["archive"]])
                seed = plan / cpv.replace("/", "__")
                self.assertTrue(recipe["flags"].startswith("-O0 -g -pipe"))
                self.assertIn(f'debug) flags="{recipe["flags"]}"', (seed / "compile.sh").read_text())
                self.assertEqual((seed / "packages").read_text(), cpv + "\n")
                self.assertEqual(json.loads((seed / "retry.json").read_text()),
                                 dict(recipe, objects={k: binaries[k] for k in recipe["dependencies"]}))
                for name, digest in recipe["files"].items():
                    path = plan / "tree" / name
                    if name.endswith("/Manifest"):
                        full = (stage / cpv / "tree" / name).read_bytes()
                        retry.check(path, recipe["tree_manifest_sha256"])
                        self.assertEqual(path.read_bytes(), b"".join(
                            line for line in full.splitlines(True) if line.startswith(b"DIST ")))
                    else:
                        retry.check(path, digest)
                build = builds[cpv]
                self.assertEqual(build["tree_commit"], "57dec8dc002a965c647f8d7acd4ffb459e7a31fc")
                self.assertEqual(build["build_ok"], recipe["release_ok"])
                self.assertEqual(build["use"], recipe["release_use"])
                self.assertEqual(build["ldflags"], recipe["release_ldflags"])
                deps = dict(json.loads(build["dependencies"]))
                expected = list(runtime.get(cpv, {}).get("dependencies", []))
                if cpv.startswith("games-"):
                    expected.extend(d for d in runtime[donor]["dependencies"]
                                    if d["cpv"].startswith("media-libs/libsdl2-"))
                self.assertEqual([d["cpv"] for d in expected], recipe["dependencies"])
                for d in expected:
                    obj = objects[d["sha256"]]
                    meta = deps[d["cpv"]]
                    self.assertEqual(meta["USE"], d["use"])
                    self.assertEqual(binaries[d["cpv"]], dict(
                        pack=obj["pack"], offset=obj["offset"], size=obj["stored_size"],
                        sha256=d["sha256"], md5=meta["BINPKGMD5"], use=d["use"]))

    def test_corrupt_binary(self):
        dep = next(iter(retry.LOCK["objects"].values()))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / dep["sha256"]
            path.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                retry.binary(Path(tmp), dep, False)


if __name__ == "__main__":
    release, stage, plan = map(Path, sys.argv[1:])
    unittest.main(argv=sys.argv[:1])
