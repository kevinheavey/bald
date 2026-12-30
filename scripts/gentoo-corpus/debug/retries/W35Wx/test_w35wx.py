"""Offline controls for the wxWidgets staging, evidence and replay gates."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

DEBUG = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(DEBUG), str(DEBUG.parent)]
from retries.W35Wx import stage, verify

SOUND = "games-misc/sound-of-sorting-0.6.6_pre20221012-r1"
DICE = "games-board/openyahtzee-1.9.3-r3"
WX = "x11-libs/wxGTK-3.2.8.1-r2"
GLIB = "dev-util/glib-utils-2.88.4"


class Staging(unittest.TestCase):
    def test_scope_and_pins(self):
        self.assertEqual(len(stage.TARGETS), 5)
        self.assertEqual(stage.TARGETS[SOUND], ["sound-of-sorting", "sorting-test"])
        self.assertEqual(stage.release.DIGESTS["base.tar"], verify.BASE)
        self.assertEqual(stage.release.REVISION, "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(stage.sources.REV, "d816a027f196fc4fa25e17e3fa50815deac0e394")
        self.assertEqual(stage.release.PILOT, "gentoo-debug/recovery-20261230/w001/part-01")
        support = stage.support()
        self.assertIn(GLIB, support)
        self.assertIn("app-eselect/eselect-wxwidgets-20230114-r1", support)
        self.assertEqual(support["x11-misc/shared-mime-info-2.5.1"]["sha256"],
                         "25b28548ec18965cc8d4eddce4afd9e07c95884e4ab8c8badc46c90776256c61")
        for invalid in ([SOUND, SOUND], ["app-text/diff-pdf"], ["../../etc"], []):
            with self.assertRaisesRegex(ValueError, "distinct"):
                stage.prepare(None, invalid, None)

    def test_no_substitution(self):
        cpv = "app-text/xchm-1.37-r1"
        dep = dict(USE="X spell", SLOT="3.2-gtk3/3.2", BINPKGMD5="a" * 32, BUILD_TIME="123")
        package = dict(cpv=cpv, build_ok=True, tree_commit=stage.release.TREE, use="nls",
                       package_use="", deps_exit=0, restrict="", license="GPL-2+",
                       dependencies=json.dumps([[cpv, dict(USE="nls", SLOT="0")], [WX, dep]]))
        runtime = dict(cpv=cpv, outputs=[dict(path="/usr/bin/xchm")], equal_use_substitutions=[],
                       dependencies=[dict(cpv=WX, use="X spell", sha256="b" * 64)])
        with patch.object(stage, "support", return_value={}), patch.object(stage, "EXTRA", set()):
            plan = stage.select(package, runtime, {}, set())
            self.assertEqual(plan["installed"][WX], dep)
            for change in (dict(deps_exit=1), dict(restrict="bindist"), dict(use="")):
                with self.assertRaisesRegex(ValueError, "release job"):
                    stage.select(dict(package, **change), runtime, {}, set())
            runtime["equal_use_substitutions"] = [WX]
            with self.assertRaisesRegex(ValueError, "release job"):
                stage.select(package, runtime, {}, set())
            runtime["equal_use_substitutions"] = []
            runtime["dependencies"][0]["use"] = "X"
            with self.assertRaisesRegex(ValueError, "variant"):
                stage.select(package, runtime, {}, set())

    def test_runner_rejects_online_modes(self):
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "out"
            command = ["bash", stage.HERE / "run.sh", tmp, output]
            for args, code in [([], 1), (["--fetch"], 2), (["--replay"], 2)]:
                result = subprocess.run(command + args, capture_output=True, text=True,
                                        env=dict(os.environ, DOCKER_HOST="tcp://example.invalid"))
                self.assertEqual(result.returncode, code)
                self.assertIn("Local Docker" if not args else "run.sh CACHE", result.stderr)
                self.assertFalse(output.exists())

    def test_cache_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(stage.fetch, "download") as net:
            path = Path(tmp) / "blob"
            with self.assertRaises(FileNotFoundError):
                stage.fetch.unpack(path, {"sha256": "0" * 64}, False)
            path.write_bytes(b"same CPV, different package")
            with self.assertRaisesRegex(ValueError, "sha256"):
                stage.fetch.unpack(path, {"sha256": "0" * 64}, False)
            with self.assertRaisesRegex(ValueError, "md5"):
                stage.fetch.check(path, "0" * 32, "md5")
            with self.assertRaises(FileNotFoundError):
                stage.prepare(Path(tmp), [SOUND], Path(tmp) / "out")
            net.assert_not_called()


class Evidence(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve()
        (root / "records/links-bfd").mkdir(parents=True)
        (root / "status").write_text("0")
        self.row = dict(USE="X spell", SLOT="3.2-gtk3/3.2", BUILD_TIME="1", BINPKGMD5="3" * 32)
        self.plan = dict(cpv=SOUND, installed={WX: self.row.copy()}, use="amd64", outputs=stage.TARGETS[SOUND],
                         archives=[dict(file="icon.png"), dict(file="sort.tar.gz")])
        self.env = dict(A="sort.tar.gz icon.png", USE="amd64", CHOST="x86_64-pc-linux-gnu",
                        CFLAGS=verify.gate.DEFAULT, CXXFLAGS=verify.gate.DEFAULT, LDFLAGS=verify.gate.LDFLAGS)
        (root / "archives").write_text(self.env["A"] + "\n")

    def save(self):
        (self.root / "effective.json").write_text(json.dumps(self.env))
        installed = dict(target=self.plan["cpv"], packages=[dict(cpv=WX, **self.row)])
        (self.root / "records/installed.json").write_text(json.dumps(installed))

    def test_both_archive_sources(self):
        self.save()
        self.assertEqual(verify.settings(self.root, self.plan), self.env)
        for bad in ("sort.tar.gz", "icon.png icon.png", "icon.png sort.tar.gz extra"):
            (self.root / "archives").write_text(bad)
            with self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, self.plan)
            self.env["A"] = bad
            self.save()
            with self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, self.plan)

    def test_variant_identity(self):
        for key in self.row:
            with self.subTest(key=key):
                original = self.row[key]
                self.row[key] = "other"
                self.save()
                with self.assertRaisesRegex(ValueError, key):
                    verify.settings(self.root, self.plan)
                self.row[key] = original

    def test_effective_flags(self):
        for key in ("CFLAGS", "CXXFLAGS", "LDFLAGS", "USE"):
            self.env[key] += " -O2"
            self.save()
            with self.assertRaisesRegex(ValueError, key):
                verify.settings(self.root, self.plan)
            self.env[key] = self.env[key].removesuffix(" -O2")
        self.env["CXXFLAGS"] += " -std=c++11"
        self.save()
        with self.assertRaisesRegex(ValueError, "CXXFLAGS"):
            verify.settings(self.root, self.plan)
        self.plan["cpv"] = DICE
        self.save()
        self.assertEqual(verify.settings(self.root, self.plan), self.env)

    def test_empty_capture(self):
        self.save()
        with self.assertRaisesRegex(ValueError, "missing target"):
            verify.verify(self.root, self.plan)

    def test_probe_and_incomplete_link(self):
        cpv = "app-editors/wxhexeditor-0.24-r4"
        home = f"/var/tmp/portage/{cpv}/"
        link = dict(cwd=home + "empty", output=home + "temp/test-tc-openmp", flavor="bfd",
                    env=dict(EBUILD_PHASE="pretend"), exit=0, output_kind="dyn",
                    output_size=500, output_sha256="a" * 64, depfile=True,
                    inputs=[dict(path="src/foo.o", error="permission denied")], response_files=[])
        self.assertEqual(verify.candidate(link, cpv), "OpenMP toolchain probe")
        link["env"]["EBUILD_PHASE"] = "compile"
        with self.assertRaisesRegex(ValueError, "incomplete capture"):
            verify.candidate(link, cpv)
        with self.assertRaisesRegex(ValueError, "failed link"):
            verify.candidate(dict(link, output="wxHexEditor", exit=1), cpv)
        link["env"]["EBUILD_PHASE"] = "configure"
        self.assertEqual(verify.candidate(dict(link, output="conftest", exit=1), cpv), "configure probe")

    def test_all_objects_and_effective_producer(self):
        record = dict(cwd="/work", args=["/usr/lib64/crti.o", "one.o", "./two.o"])
        direct = [dict(path=n + ".o", sha256=n) for n in ("one", "two")]
        objects = {n: dict(producers=["GNU C++ -O0 -g"]) for n in ("one", "two")}
        verify.check_objects(record, direct, objects)
        with patch.object(verify.gate, "dwarf", return_value=(140, ["GNU C++ -O0 -g"])):
            with self.assertRaisesRegex(ValueError, "linked DWARF"):
                verify.linked_dwarf(self.root / "ref", direct, objects)
        with self.assertRaisesRegex(ValueError, "coverage"):
            verify.check_objects(record, direct[:1], objects)
        objects["two"]["producers"] = ["GNU C++ -O0 -ggdb"]
        with self.assertRaisesRegex(ValueError, "literal"):
            verify.check_objects(record, direct, objects)
        prefix = ("[ 2] .debug_info PROGBITS 0000 0040 0024\n"
                  "(DW_TAG_compile_unit)\nDW_AT_producer : GNU C++ ")
        good = Mock(stdout=(prefix + "-g -O0").encode(), stderr=b"")
        with patch.object(verify.gate.subprocess, "run", return_value=good):
            self.assertEqual(verify.gate.dwarf(self.root / "two.o"), (36, ["GNU C++ -g -O0"]))
        for flags in ("-O0 -g -O2", "-O0 -g -g0", "-g", "-O0"):
            readelf = Mock(stdout=(prefix + flags).encode(), stderr=b"")
            with patch.object(verify.gate.subprocess, "run", return_value=readelf):
                with self.assertRaisesRegex(ValueError, "non-debug"):
                    verify.gate.dwarf(self.root / "two.o")

    def test_output_and_digest_are_independent(self):
        data = b"\x7fELF\2\1" + bytes(10) + b"\3\0>\0abcd"
        new, old = self.root / "rebuilt", self.root / "reference"
        new.write_bytes(data)
        old.write_bytes(data)
        digest = hashlib.sha256(data).hexdigest()
        record = dict(output_size=len(data), output_sha256=digest, output_kind="dyn")
        self.assertEqual(verify.compare(new, old, record), digest)
        with self.assertRaisesRegex(ValueError, "differs"):
            verify.compare(new, old, dict(record, output_sha256="0" * 64))
        old.write_bytes(data[:-1] + b"e")
        with self.assertRaisesRegex(ValueError, "differs"):
            verify.compare(new, old, record)


# With a completed private run, use an independent DWARF parser on exactly
# the replayed links. The setup/pretend probes deliberately lack debug info.
if "W35WX_RUN" in os.environ:
    import producer_gate

    class CompletedBatch(unittest.TestCase):
        def test_real_captures(self):
            run = Path(os.environ["W35WX_RUN"]).resolve()
            for cpv, expected in stage.TARGETS.items():
                with self.subTest(cpv=cpv):
                    seed = cpv.replace("/", "__")
                    plan = json.loads((run / seed / "plan.json").read_bytes())
                    report = json.loads((run / "evidence" / (seed + ".json")).read_bytes())
                    capture = run / "recaptured" / seed
                    self.assertEqual((run / seed / "build.exit").read_text().strip(), "0")
                    log = (run / seed / "build.log").read_text(errors="replace")
                    gtk = log.index("x11-libs/gtk+-3.24.52::gentoo")
                    before = log[:gtk].splitlines()
                    checks = ["1.18.4", "1.58.2", "1.58.2", "2.5.1", "/usr/bin/glib-genmarshal",
                              "/usr/bin/glib-mkenums", "intltoolize absent", "intltool-merge absent",
                              "itstool absent"]
                    start = before.index(checks[0])
                    self.assertEqual(before[start:start + len(checks)], checks)
                    self.assertTrue(report["ok"])
                    self.assertEqual(report["cpv"], cpv)
                    self.assertEqual(report["installed"], len(plan["installed"]))
                    self.assertEqual(verify.settings(capture, plan), report["effective"])
                    self.assertEqual(set(expected), report["outputs"].keys())
                    self.assertEqual(plan["archives"], report["archives"])
                    for archive in report["archives"]:
                        path = run / seed / "build/distfiles" / archive["file"]
                        stage.sources.verify(path, archive["sha256"], archive["size"], path.name)
                        self.assertGreaterEqual(log.count(path.name + ": OK"), 2)
                    cache, objects = {}, {}
                    for name, link in report["outputs"].items():
                        record = capture / "records/links-bfd" / link["record"]
                        stage.fetch.check(record, link["capture_sha256"])
                        raw = json.loads(record.read_bytes())
                        self.assertEqual(raw["output"], name)
                        self.assertEqual(link["status"], "identical")
                        self.assertEqual(link["exit"], 0)
                        self.assertEqual(link["reference_exit"], 0)
                        self.assertEqual(link["linker_sha256"], verify.gate.LINKER)
                        self.assertEqual(link["input_count"], len(raw["inputs"]))
                        self.assertEqual(link["size"], raw["output_size"])
                        self.assertEqual(link["reference_sha256"], raw["output_sha256"])
                        self.assertEqual(link["output_sha256"], raw["output_sha256"])
                        stage.fetch.check(capture / "reference" / name, link["output_sha256"])
                        result = producer_gate.screen(raw, cpv, capture / "store", cache, objects)
                        self.assertEqual(result["errors"], [])
                        self.assertEqual(result["direct_objects"], link["direct_objects"])
                        self.assertGreater(link["dwarf"]["debug_info_bytes"], 0)
                        self.assertEqual(link["dwarf"]["compilation_units"], sum(
                            len(objects[o["sha256"]]["producers"]) for o in link["direct_objects"]))
                    self.assertEqual({h: v for h, v in objects.items() if v}, report["objects"])


if __name__ == "__main__":
    unittest.main()
