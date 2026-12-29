"""Offline integration tests. Supply a verified cache and all-target stage."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

import stage
import verify


class GameDeps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plans = stage.plans(cache, stage.TARGETS, False)

    def test_providers(self):
        self.assertEqual(len(self.plans), 13)
        seen = set()
        sdl = []
        for cpv, plan in self.plans.items():
            with self.subTest(cpv=cpv):
                seed = out / cpv.replace("/", "__")
                staged = json.loads((seed / "retry.json").read_text())
                archives = staged.pop("archives")
                if cpv in stage.COMPAT:
                    self.assertEqual(staged.pop("compat"), stage.COMPAT[cpv])
                    helper = (seed / "compile.sh").read_text()
                    self.assertIn("-O0 -g -pipe", helper)
                    self.assertIn(stage.COMPAT[cpv], helper)
                self.assertEqual(plan, staged)
                self.assertEqual((seed / "packages").read_text().strip(), cpv)
                self.assertEqual((seed / "package.use").read_text(), plan["package_use"])
                self.assertTrue(archives)
                for archive in archives:
                    self.assertEqual(archive["cpv"], cpv)
                    stage.check(seed / "distfiles" / archive["file"], archive["sha256"])
                for name, dep in plan["objects"].items():
                    seen.add((name, dep["md5"], dep["sha256"]))
                    path = seed / "binpkgs" / (name + ".gpkg.tar")
                    stage.check(path, dep["sha256"])
                    stage.check(path, dep["md5"], "md5")
                if "media-libs/libsdl-1.2.68" in plan["objects"]:
                    sdl.append(cpv)
                    self.assertIn("media-libs/libsdl2-2.32.10", plan["objects"])
                self.assertEqual(plan["headers"], (seed / stage.PROTO).exists())
        self.assertEqual(len(sdl), 9)
        self.assertEqual(seen, {tuple(line.split()) for line in
                                (stage.HERE / "providers").read_text().splitlines()})

    def test_mixer(self):
        key = "media-libs/sdl-mixer-1.2.12_p20260511"
        variants = {p["cpv"]: p["objects"][key] for p in self.plans.values() if key in p["objects"]}
        self.assertEqual(len(variants), 3)
        self.assertEqual(len({d["sha256"] for d in variants.values()}), 2)
        for cpv, dep in variants.items():
            self.assertEqual("vorbis" in dep["use"].split(), cpv.startswith("games-puzzle/"))

    def test_jpeg_probe(self):
        donor = "games-emulation/generator-0.35_p4-r1"
        name = "media-libs/libjpeg-turbo-3.1.4.1"
        bomber = self.plans["games-action/bomberclone-0.11.9-r1"]
        self.assertEqual(bomber["extras"], {name: donor})
        self.assertEqual(bomber["objects"][name], self.plans[donor]["objects"][name])

    def test_corruption(self):
        plan = self.plans["games-action/deathchase3d-0.9-r1"]
        dep = next(iter(plan["objects"].values()))
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / dep["sha256"]).write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                stage.binary(Path(tmp), dep, False)

    def test_archive_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "records").mkdir()
            (root / "status").write_text("0")
            (root / "records/installed.json").write_text('{"target":"game","packages":[]}')
            plan = dict(cpv="game", base={}, objects={}, archives=[dict(file="game.tar")], use="")
            effective = dict(A="game.tar", USE="", LDFLAGS=verify.LDFLAGS,
                             CFLAGS=verify.DEFAULT, CXXFLAGS=verify.DEFAULT)
            (root / "effective.json").write_text(json.dumps(effective))
            (root / "archives").write_text("game.tar")
            verify.metadata(root, plan)
            effective["CFLAGS"] += " -O3"
            (root / "effective.json").write_text(json.dumps(effective))
            with self.assertRaisesRegex(ValueError, "unexpected CFLAGS"):
                verify.metadata(root, plan)
            effective["CFLAGS"] = verify.DEFAULT
            (root / "effective.json").write_text(json.dumps(effective))
            (root / "archives").write_text("game.tar game.tar")
            with self.assertRaisesRegex(ValueError, "archive mismatch"):
                verify.metadata(root, plan)


if __name__ == "__main__":
    cache, out = map(Path, sys.argv[1:])
    unittest.main(argv=sys.argv[:1])
