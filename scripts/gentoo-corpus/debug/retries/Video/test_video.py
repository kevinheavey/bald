"""Focused tests for the three Video retries."""
import copy
from pathlib import Path
import tempfile
import unittest

import check_video as video
import retry


class VideoTests(unittest.TestCase):
    def test_recipe_set(self):
        self.assertEqual(retry.LOCK["packages"].keys(), video.FINAL.keys())
        for cpv, recipe in retry.LOCK["packages"].items():
            pf = cpv.split("/")[1]
            self.assertIn(f"media-video/{pf.split('-')[0]}/{pf}.ebuild", recipe["files"])
            self.assertEqual(recipe["file"], Path(recipe["source"]).name)
            deps = set() if "dvbsnoop" in pf else set(retry.LOCK["objects"])
            self.assertEqual(set(recipe["dependencies"]), deps)

    def test_corrupt_cached_binary(self):
        with tempfile.TemporaryDirectory() as tmp:
            dep = next(iter(retry.LOCK["objects"].values()))
            (Path(tmp) / dep["sha256"]).write_bytes(b"invalid")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                retry.binary(Path(tmp), dep, False)

    def test_compile_metadata(self):
        cpv = "media-video/cpvts-1.2-r1"
        archive = "cpvts-1.2.tgz"
        env = dict(A=archive, USE="amd64 abi_x86_64 elibc_glibc kernel_linux",
                   CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe")
        installed = {k: dict(BINPKGMD5=v) for k, v in video.LOCK["base"].items()}
        installed.update({k: dict(BINPKGMD5=v["md5"]) for k, v in video.LOCK["objects"].items()})
        video.validate_metadata(cpv, env, archive, installed)
        for key in ("A", "USE", "CFLAGS", "CXXFLAGS"):
            with self.assertRaises(ValueError):
                video.validate_metadata(cpv, dict(env, **{key: ""}), archive, installed)
        with self.assertRaises(ValueError):
            video.validate_metadata(cpv, env, "", installed)
        for name in installed:
            wrong = copy.deepcopy(installed)
            wrong[name]["BINPKGMD5"] = "bad"
            with self.assertRaises(ValueError):
                video.validate_metadata(cpv, env, archive, wrong)

    def test_dvb_dialect_only_for_c(self):
        cpv = "media-video/dvbsnoop-1.4.50-r3"
        archive = video.LOCK["packages"][cpv]["file"]
        env = dict(A=archive, USE="amd64 abi_x86_64 elibc_glibc kernel_linux",
                   CFLAGS="-O0 -g -pipe -std=gnu17", CXXFLAGS="-O0 -g -pipe")
        installed = {k: dict(BINPKGMD5=v) for k, v in video.LOCK["base"].items()}
        video.validate_metadata(cpv, env, archive, installed)
        with self.assertRaises(ValueError):
            video.validate_metadata(cpv, dict(env, CXXFLAGS=env["CFLAGS"]), archive, installed)

    def test_exclude_probes_and_failed_links(self):
        binary = Path("/build/lsdvd")
        good = dict(cwd="/build", output="lsdvd", exit=0, output_sha256="a",
                    env=dict(EBUILD_PHASE="compile"))
        records = dict(probe=dict(good, output="conftest"), failed=dict(good, exit=1),
                       stale=dict(good, output_sha256="b"), tool=dict(good, cwd="/tool"),
                       configure=dict(good, env=dict(EBUILD_PHASE="configure")))
        with self.assertRaises(ValueError):
            video.final_link(records, binary, "a")
        records["final"] = good
        self.assertEqual(video.final_link(records, binary, "a"), "final")
        with self.assertRaises(ValueError):
            video.final_link(dict(records, duplicate=good), binary, "a")

    def test_every_unit(self):
        unit = "DW_TAG_compile_unit\n DW_AT_producer : GNU C -g -O0 -pipe\n"
        self.assertEqual(len(video.producers(unit * 2)), 2)
        for flags in ("-g", "-O0", "-g -O0 -O2", "-g0 -O0", "-g -Og", "-g -O00"):
            with self.assertRaises(ValueError):
                video.producers(unit + unit.replace("-g -O0", flags))
        for info in ("", unit + "DW_TAG_compile_unit"):
            with self.assertRaises(ValueError):
                video.producers(info)


if __name__ == "__main__":
    unittest.main()
