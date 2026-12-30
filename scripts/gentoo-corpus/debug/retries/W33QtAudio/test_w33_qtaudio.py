"""Offline negative controls and optional checks of all five real captures."""
import hashlib
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import stage
import verify


class QtAudioInputs(unittest.TestCase):
    def test_exact_targets_only(self):
        targets = list(stage.TARGETS)
        self.assertEqual(len(targets), 5)
        with patch.object(stage.qt, "prepare") as base:
            for invalid in ([], ["media-sound/vmpk-0.9.1"], ["../qjackctl"], targets * 2):
                with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "exact"):
                    stage.prepare(None, None, invalid, False)
            base.assert_not_called()

    def test_same_use_is_insufficient(self):
        name = stage.TOOLS
        first, second = stage.DONORS[name]
        info = dict(USE="linguist", SLOT="6/6.11.3", BINPKGMD5="a" * 32, BUILD_TIME="123")
        build = dict(cpv="media-sound/qmidiarp-0.7.2", dependencies=json.dumps([[name, info]]))
        donors = {first: {name: dict(info, sha256="b" * 64)},
                  second: {name: dict(info, BINPKGMD5="c" * 32)}}
        chosen = stage.supplements(build, {}, donors)
        self.assertEqual(set(chosen), {name})
        self.assertEqual(chosen[name]["runtime_cpv"], first)
        for key in info:
            with self.subTest(key=key), patch.dict(donors[first][name], {key: "wrong"}):
                with self.assertRaisesRegex(ValueError, "unique exact provider"):
                    stage.supplements(build, {}, donors)
        donors[second][name] = dict(info)
        with self.assertRaisesRegex(ValueError, "unique exact provider"):
            stage.supplements(build, {}, donors)

    def test_reject_corrupt_cache_and_plan(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            digest = "a" * 64
            (root / digest).write_bytes(b"truncated GPKG")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                stage.qt.binary(root, {"sha256": digest}, False)
            path = root / "retry.json"
            path.write_text(json.dumps({"recipe": {"cpv": next(iter(stage.TARGETS))}}))
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                stage.checked_plan(path)

    def test_docbook_is_a_separate_verified_input(self):
        data = b"test DTD"
        build = dict(dependencies=json.dumps([[stage.DTD["cpv"], {}]]))
        with TemporaryDirectory() as tmp, patch.dict(stage.DTD, sha256=hashlib.sha256(data).hexdigest()):
            root = Path(tmp)
            seed = root / "seed"
            seed.mkdir()
            archive = root / stage.DTD["file"]
            archive.write_bytes(data)
            manifest = root / "tree/app-text/docbook-xml-dtd/Manifest"
            manifest.parent.mkdir(parents=True)
            prefix = f"DIST {archive.name} {len(data)} SHA512 "
            manifest.write_text(prefix + hashlib.sha512(data).hexdigest())
            stage.stage_dtd(root, root, seed, build, False)
            self.assertEqual(list(seed.iterdir()), [seed / archive.name])
            self.assertEqual((seed / archive.name).read_bytes(), data)
            with self.assertRaisesRegex(ValueError, "DocBook dependency"):
                stage.stage_dtd(root, root, seed, dict(dependencies="[]"), False)
            manifest.write_text(prefix + "0" * 128)
            with self.assertRaisesRegex(ValueError, "sha512 mismatch"):
                stage.stage_dtd(root, root, seed, build, False)
            archive.write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                stage.stage_dtd(root, root, seed, build, False)

    def test_installed_identity(self):
        name = stage.SVG
        provider = dict(BINPKGMD5="a" * 32, SLOT="6", BUILD_TIME="123", USE="amd64 gui")
        installed = dict(provider, cpv=name, USE="gui amd64")
        verify.check_packages([installed], {name: provider})
        for field in provider:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "variant"):
                verify.check_packages([dict(installed, **{field: "bad"})], {name: provider})


class QtAudioEvidence(unittest.TestCase):
    def test_single_compile_link(self):
        for cpv, spec in stage.TARGETS.items():
            link = dict(cwd=f"/var/tmp/portage/{cpv}/work/build", output="src/" + spec["output"],
                        exit=0, output_kind="dyn", flavor="bfd", depfile=True,
                        env={"EBUILD_PHASE": "compile"}, output_size=42, output_sha256="b" * 64)
            final = ("final", link)
            probe = ("probe", dict(link, env={"EBUILD_PHASE": "configure"}))
            failed = ("failed", dict(link, exit=1))
            name, _, excluded = verify.select([probe, final, failed], cpv)
            self.assertEqual(name, "final")
            self.assertEqual([r["reason"] for r in excluded], ["configure probe", "failed link"])
            for bad in ([probe, failed], [final, final], [("other", dict(link, output="moc"))],
                        [("stale", dict(link, cwd="/var/tmp/portage/other/work"))]):
                with self.subTest(cpv=cpv, bad=bad), self.assertRaises(ValueError):
                    verify.select(bad, cpv)

    def test_last_flags_and_path_resolution(self):
        def check(flags, path="src/main.o"):
            entry = dict(directory="/build", command=f"g++ {flags} -o src/main.o -c main.cpp",
                         output="/build/src/main.o")
            verify.check_commands([entry], "/build", [{"path": path}])

        check("-O2 -g0 -O0 -g -pipe")
        check("-g -O0", "./src/main.o")
        for flags in ("-g", "-O0", "-O0 -g -O", "-O0 -g -O2", "-g -O0 -Os", "-O0 -g -g0",
                      "-O0 -g -ggdb0", "-O0 -g3", "-Wl,-O0 -g"):
            with self.subTest(flags=flags), self.assertRaisesRegex(ValueError, "flags"):
                check(flags)
        with self.assertRaisesRegex(ValueError, "objects differ"):
            check("-O0 -g", "../src/main.o")

    def test_archive_observations(self):
        archive = "vmpk-0.9.1.tar.bz2"
        verify.check_archives(archive, archive, (archive + "\n") * 2)
        for effective, log in (("", archive), (archive, ""), ("other", archive), (archive, "other"),
                               (archive, archive + "\nother"), (archive, archive + " " + archive)):
            with self.subTest(log=log), self.assertRaisesRegex(ValueError, "compile A"):
                verify.check_archives(archive, effective, log)


class QtAudioLive(unittest.TestCase):
    @unittest.skipUnless(os.getenv("W33_QTAUDIO_RUN"), "set W33_QTAUDIO_RUN to a complete run")
    def test_verified_captures(self):
        run = Path(os.environ["W33_QTAUDIO_RUN"]).resolve()
        expected = {"kmetronome": 17, "qjackctl": 29, "qmidiarp": 30, "qsynth": 23,
                    "vmpk": 18}
        for cpv, spec in stage.TARGETS.items():
            with self.subTest(cpv=cpv):
                seed = run / cpv.replace("/", "__")
                root = run / "recaptured" / seed.name
                plan = stage.checked_plan(seed / "retry.json")
                self.assertEqual(plan["recipe"]["cpv"], cpv)
                for name, provider in plan["providers"].items():
                    path = seed / "binpkgs" / (name + ".gpkg.tar")
                    stage.qt.check(path, provider["sha256"])
                    stage.qt.check(path, provider["BINPKGMD5"], "md5")
                report = verify.verify(seed / "retry.json", root)
                self.assertEqual(report, json.loads((seed / "evidence.json").read_bytes()))
                self.assertEqual(report["A"], spec["archive"])
                self.assertEqual(len(report["direct_objects"]), expected[spec["output"]])
                self.assertEqual(len(report["producers"]), expected[spec["output"]])
                self.assertTrue(all(e["reason"] == "configure probe" for e in report["excluded"]))
                self.assertEqual((seed / "relink.sha256").read_text().split(),
                                 [report["output_sha256"], report["output"]])


if __name__ == "__main__":
    unittest.main()
