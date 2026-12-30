"""Offline W33Window regressions. W33_WINDOW_RUN optionally checks a real batch."""
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import window

sys.path.insert(0, str(window.DEBUG.parent))
import verify

CLOCK = "x11-plugins/wmclockmon-1.0.0"
EXPECTED = {
    "x11-plugins/wmbattery-2.56": ["wmbattery"],
    CLOCK: ["wmclockmon", "wmclockmon-cal", "wmclockmon-config"],
    "x11-plugins/wmfire-1.2.7": ["wmfire"],
    "x11-plugins/wmforkplop-0.9.3-r3": ["wmforkplop"],
    "x11-plugins/wmweather+-2.18-r1": ["wmweather+"],
}

# Include ar and ranlib metadata. The five member payloads alone did not
# catch timestamps that changed the captured input digests on each build.
WEATHER_ARCHIVES = {
    "wmgeneral/libwmgeneral.a": "cb3e368774c588cb50d9787573fdf2e9ee3db3a170a5f57443c978dc682fff86",
    "wmgeneral/libwmgeneral-x11.a": "5195879bfa545a46ec9fa74abcfb39375770d9356acabcf5a50d3bdd33706025",
    "b0rken/libb0rken.a": "f0a17a43c74d2fe5474fa2fd29c8f14799e777d7d75a2cc4d11c20a6e7b161c5",
}


class WindowTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.links = self.root / "records/links-bfd"
        self.links.mkdir(parents=True)

    def test_scope(self):
        self.assertEqual(window.TARGETS.keys(), EXPECTED.keys())
        for invalid in (["x11-plugins/wmweather-2.18-r1"], [CLOCK, CLOCK], ["wmfire"]):
            with patch.object(sys, "argv", ["window.py", str(self.root), *invalid, "--fetch"]), \
                    patch("sys.stderr"), patch.object(window, "prepare") as prepare:
                with self.assertRaises(SystemExit) as error:
                    window.main()
                self.assertEqual(error.exception.code, 2)
                prepare.assert_not_called()

    def test_no_download_on_offline_cache_miss_or_corruption(self):
        path = self.root / "packages.parquet"
        with patch("subprocess.run") as run:
            with self.assertRaises(FileNotFoundError):
                window.rows(self.root, "packages", "cpv", [CLOCK], False)
            path.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "sha256"):
                window.rows(self.root, "packages", "cpv", [CLOCK], False)
            with self.assertRaisesRegex(ValueError, "sha256"):
                window.unpack(path, dict(sha256="0" * 64), False)
            with self.assertRaisesRegex(ValueError, "md5"):
                window.unpack(path, dict(sha256=verify.replay.sha256(path), md5="0" * 32), False)
            run.assert_not_called()

    def test_compile_metadata(self):
        name = "wmclockmon-1.0.0.tar.xz"
        provider = dict(BINPKGMD5="a" * 32, SLOT="3", USE="amd64 X", BUILD_TIME="123")
        plan = dict(recipe=dict(cpv=CLOCK, archives=[dict(file=name)]), use="amd64",
                    providers={"x11-libs/gtk+-3.24.52": provider}, support={}, base_tools={})
        package = dict(provider, cpv="x11-libs/gtk+-3.24.52")
        installed = self.root / "records/installed.json"
        installed.write_text(json.dumps(dict(target=CLOCK, packages=[package])))
        (self.root / "status").write_text("0\n")
        effective = dict(A=name, USE="amd64", CHOST="x86_64-pc-linux-gnu", CFLAGS=verify.gate.DEFAULT,
                         CXXFLAGS=verify.gate.DEFAULT, LDFLAGS=verify.gate.LDFLAGS)
        env = self.root / "effective.json"
        env.write_text(json.dumps(effective))
        raw = self.root / "archives"
        for bad in ("", "other", name + " extra", name + "\nother"):
            raw.write_text(bad)
            with self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, plan)
        raw.write_text((name + "\n") * 2)
        self.assertEqual(verify.settings(self.root, plan), effective)
        plan["recipe"]["archives"][0]["sha256"] = "0" * 64
        (self.root / name).write_bytes(b"wrong source")
        with self.assertRaisesRegex(ValueError, "wrong distfile"):
            verify.verify(self.root, plan, self.root)
        for change in (dict(A="other"), dict(USE=""), dict(CHOST="other"),
                       dict(CFLAGS="-O0 -g -pipe -O2"),
                       dict(CXXFLAGS="-O2"), dict(LDFLAGS="")):
            env.write_text(json.dumps(effective | change))
            with self.assertRaises(ValueError):
                verify.settings(self.root, plan)
        env.write_text(json.dumps(effective))
        for change in (dict(BINPKGMD5="b" * 32), dict(USE="amd64"), dict(SLOT="2"), dict(BUILD_TIME="1")):
            installed.write_text(json.dumps(dict(target=CLOCK, packages=[package | change])))
            with self.assertRaisesRegex(ValueError, "wrong provider"):
                verify.settings(self.root, plan)

    def test_all_three_clock_links_required(self):
        row = dict(cwd=f"/var/tmp/portage/{CLOCK}/work", output="wmclockmon",
                   flavor="bfd", exit=0, output_kind="dyn", depfile=True,
                   output_size=42, output_sha256="a" * 64, env=dict(EBUILD_PHASE="compile"))
        (self.links / "probe.json").write_text(json.dumps(dict(row, output="conftest", exit=1)))
        for name in EXPECTED[CLOCK]:
            with self.assertRaisesRegex(ValueError, "wrong final links"):
                verify.select(self.root, CLOCK, EXPECTED[CLOCK])
            (self.links / (name + ".json")).write_text(json.dumps(dict(row, output=name)))
        links, excluded = verify.select(self.root, CLOCK, EXPECTED[CLOCK])
        self.assertEqual(sorted(links), EXPECTED[CLOCK])
        self.assertEqual(excluded, {"probe.json": "configure probe"})
        for change in ({}, dict(output="unexpected"), dict(exit=1), dict(depfile=False),
                       dict(env=dict(EBUILD_PHASE="install")), dict(cpv="other/package-1")):
            (self.links / "bad.json").write_text(json.dumps(row | change))
            with self.assertRaises(ValueError):
                verify.select(self.root, CLOCK, EXPECTED[CLOCK])

    def test_all_compilation_units_and_last_option(self):
        section = b"] .debug_info PROGBITS 0 0 1a\n"
        cu = b"(DW_TAG_compile_unit)\n DW_AT_producer : GNU C23 16.2.1 "
        good = cu + b"-g -O2 -O0\n"
        with patch.object(verify.gate.subprocess, "run") as read:
            read.return_value.stderr = b""
            read.return_value.stdout = section + good
            self.assertEqual(verify.gate.dwarf("elf")[0], 26)
            for bad in (b"-g -O0 -O", b"-g -O0 -Os", b"-O0 -g -g0", b"-O0", b"-g"):
                read.return_value.stdout = section + good + cu + bad
                with self.assertRaises(ValueError):
                    verify.gate.dwarf("elf")

    def test_match_units_by_identity_and_multiplicity(self):
        producer = "GNU C23 -g -O0"
        a = ("a.c", "/pkg", producer)
        b = ("b.c", "/pkg", producer)
        libc = ("atexit.c", "/glibc", "GNU C11 -g -O2")
        self.assertEqual(verify.match_units([a, b], [libc], [a, libc, b]), [producer, producer])
        for bad in ([a, a, libc], [a, b], [a, b, libc, libc], [a, b, (libc[0], "/pkg", libc[2])],
                    [a, b, (libc[0], libc[1], producer)], [a, ("b.c", "/pkg", producer + " -O2"), libc]):
            with self.assertRaisesRegex(ValueError, "unmatched"):
                verify.match_units([a, b], [libc], bad)
        with patch.object(verify, "unit_ids", return_value=(26, [("b.c", "/pkg", "-g3 -O0")])):
            with self.assertRaisesRegex(ValueError, "literal -g"):
                verify.target_units(None, ["-g3 -O0"])

    def test_archive_checks(self):
        with self.assertRaisesRegex(ValueError, "wrong libc_nonshared"):
            verify.glibc_unit(dict(inputs=[dict(path=verify.LIBC, sha256="0" * 64)]), self.root)
        with patch.object(verify.subprocess, "run"), self.assertRaisesRegex(ValueError, "wrong glibc member"):
            verify.glibc_unit(dict(inputs=[dict(path=verify.LIBC, sha256=verify.LIBC_SHA)]), self.root)
        thin = self.root / "thin.a"
        thin.write_bytes(b"!<thin>\n")
        with self.assertRaisesRegex(ValueError, "ordinary archive"):
            verify.members(thin, self.root)


@unittest.skipUnless(os.getenv("W33_WINDOW_RUN"), "set W33_WINDOW_RUN to check real captures")
class BatchTests(unittest.TestCase):
    def setUp(self):
        self.run_dir = Path(os.environ["W33_WINDOW_RUN"]).resolve()

    def test_gentoo_dist_checksums(self):
        manifest = {row for path in (self.run_dir / "tree").glob("*/*/Manifest")
                    for row in path.read_text().splitlines()}
        files = list(self.run_dir.glob("x11-plugins__*/distfiles/*"))
        self.assertEqual(len({path.name for path in files}), 7)
        for path in files:
            data = path.read_bytes()
            line = (f"DIST {path.name} {len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
                    f"SHA512 {hashlib.sha512(data).hexdigest()}")
            self.assertTrue(line in manifest, path.name)

    def test_real_batch(self):
        run = self.run_dir
        results = run / "recaptured"
        self.assertEqual({p.name.replace("__", "/") for p in results.iterdir()}, EXPECTED.keys())
        for cpv, outputs in EXPECTED.items():
            with self.subTest(cpv=cpv):
                seed = cpv.replace("/", "__")
                plan = json.loads((run / seed / "plan.json").read_bytes())
                root = results / seed
                self.assertEqual((root / "guest.status").read_text().strip(), "0")
                evidence = json.loads((root / "evidence.json").read_bytes())
                recipe = window.check_recipe(run / "sources" / cpv, run / "tree", cpv)
                self.assertEqual(plan["recipe"], recipe)
                self.assertEqual(plan["outputs"], outputs)
                for name, provider in plan["providers"].items():
                    path = run / seed / "binpkgs" / (name + ".gpkg.tar")
                    window.check(path, provider["sha256"])
                    window.check(path, provider["BINPKGMD5"], "md5")
                gtk = cpv in (CLOCK, "x11-plugins/wmfire-1.2.7")
                self.assertEqual(window.MIME in plan["support"], gtk)
                self.assertEqual(window.GLVND in plan["providers"], gtk)
                if gtk:
                    self.assertEqual(plan["providers"][window.GLVND]["sha256"], window.GLVND_SHA)
                if freetype := plan["providers"].get("media-libs/freetype-2.15.0"):
                    self.assertEqual("harfbuzz" in freetype["USE"].split(), "wmforkplop" not in cpv)
                self.assertEqual(evidence, verify.verify(root, plan, run / seed / "distfiles"))
                for link in evidence["links"]:
                    self.assertFalse((root / "final" / link["output"]).stat().st_mode & 0o111)
                    self.assertEqual(bool(link["system"]), cpv == verify.WEATHER)
                    if cpv == verify.WEATHER:
                        record = json.loads((root / "records/links-bfd" / link["record"]).read_bytes())
                        libs = [i.get("real", i["path"]) for i in record["inputs"]]
                        self.assertNotIn("/usr/lib/libm.so.6", libs)
                        self.assertIn("/usr/lib64/libm.so.6", libs)
                        self.assertEqual(link["system"][0]["file"], "atexit.c")
                        self.assertEqual(len(link["producers"]), 23)
                        self.assertEqual(len(link["direct_objects"]), 19)
                        digests = {i["path"]: i["sha256"] for i in record["inputs"]
                                   if i["path"] in link["archives"]}
                        self.assertEqual(digests, WEATHER_ARCHIVES)
                        skipped = [name for a in link["archives"].values()
                                   for name, obj in a.items() if not obj["linked"]]
                        self.assertEqual(skipped, ["rcfile.o"])


if __name__ == "__main__":
    unittest.main()
