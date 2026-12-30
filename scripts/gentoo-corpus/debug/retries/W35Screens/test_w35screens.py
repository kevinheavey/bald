"""Focused offline checks. Set W35_RESULTS to audit all five completed retries."""

import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1]), str(HERE.parents[2])]
import stage
import verify

PIN = dict(USE="amd64 X", SLOT="0", BUILD_TIME="123", BINPKGMD5="a" * 32)
BASE = stage.release.DIGESTS["base.tar"]


class Inputs(unittest.TestCase):
    def setUp(self):
        snapshot = {n: PIN for n in (stage.GL, stage.PROTO, *stage.GLIB_TOOLS, stage.MIME)}
        snapshot[stage.SHOT] = {"USE": "amd64"}
        self.builds = {
            stage.SHOT: dict(dependencies=json.dumps(snapshot), tree_commit=stage.release.TREE,
                             deps_exit=0, build_ok=True, restrict="", use="amd64", package_use=""),
            stage.QT: dict(dependencies=json.dumps({stage.GL: PIN})),
        }
        gl = dict(cpv=stage.GL, sha256="b" * 64, use=PIN["USE"])
        self.jobs = {k: dict(base_sha256=BASE, equal_use_substitutions=[], dependencies=deps)
                     for k, deps in [(stage.SHOT, []), (stage.QT, [gl])]}

    def test_exact_provider_and_explicit_tool_fallback(self):
        job = stage.plan(stage.SHOT, self.builds, self.jobs)
        self.assertEqual(job["providers"][stage.GL]["origin"], stage.QT)
        stage.select_tools(job, True)
        self.assertIn(stage.MIME, job["support"])
        stage.select_tools(job, False)
        self.assertEqual(job["support"], {})
        self.assertEqual(job["providers"][stage.MIME]["BINPKGMD5"], PIN["BINPKGMD5"])

    def test_reject_different_build_or_variant(self):
        for key in PIN:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "variant mismatch"):
                self.builds[stage.QT]["dependencies"] = json.dumps({stage.GL: {**PIN, key: "wrong"}})
                stage.plan(stage.SHOT, self.builds, self.jobs)

    def test_reject_substitutions(self):
        for origin in self.jobs:
            with self.subTest(origin=origin), self.assertRaises(ValueError):
                self.jobs[origin]["equal_use_substitutions"] = [stage.GL]
                stage.plan(stage.SHOT, self.builds, self.jobs)
            self.jobs[origin]["equal_use_substitutions"] = []

    def test_source_mirror_only_retries_transient_errors(self):
        mirror = stage.SourceMirror.__new__(stage.SourceMirror)
        mirror.offline = False
        for code in (503, 403):
            error = ValueError("mirror failed")
            error.__cause__ = stage.HTTPError("", code, "error", {}, None)
            with patch.object(stage.sources.Release, "get", side_effect=[error, "ok"]) as get, \
                    patch.object(stage.time, "sleep"), patch("sys.stderr"):
                if code == 503:
                    self.assertEqual(mirror.get("test"), "ok")
                else:
                    with self.assertRaises(ValueError):
                        mirror.get("test")
                    get.assert_called_once()

    def test_offline_miss_and_tamper(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(subprocess, "run") as run:
            path = Path(tmp) / "archive"
            with self.assertRaises(FileNotFoundError):
                stage.fetch(path, "https://example.invalid/", "0" * 64, False)
            run.assert_not_called()
            data = b"archive"
            path.write_bytes(data)
            pins = {a: hashlib.new(a.lower(), data).hexdigest() for a in ("SHA512", "BLAKE2B")}
            stage.verify_dist(path, len(data), pins)
            for key in pins:
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                    stage.verify_dist(path, len(data), {**pins, key: "wrong"})
            with self.assertRaisesRegex(ValueError, "md5 mismatch"):
                stage.check(path, hashlib.sha256(data).hexdigest(), "0" * 32)


class Capture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / "records").mkdir()
        (self.root / "status").write_text("0")
        self.installed = dict(target=stage.QT, packages=[dict(cpv=stage.GL, **PIN)])
        self.env = dict(CFLAGS=verify.gate.DEFAULT, CXXFLAGS=verify.gate.DEFAULT,
                        LDFLAGS=verify.gate.LDFLAGS, A="code.tar.gz fixes.tar.xz", USE="amd64")
        (self.root / "archives").write_text(self.env["A"])
        files = self.env["A"].split()
        config = dict(cpv=stage.QT, use="amd64", files=["distfiles/ab/" + f for f in files])
        recipe = dict(cpv=stage.QT, configurations=[config], archives=[dict(file=f) for f in files])
        self.job = dict(cpv=stage.QT, use="amd64", providers={stage.GL: PIN}, support={},
                        snapshot={stage.GL: PIN}, recipe=recipe)

    def validate(self):
        (self.root / "records/installed.json").write_text(json.dumps(self.installed))
        (self.root / "effective.json").write_text(json.dumps(self.env))
        return verify.settings(self.root, self.job, set())

    def test_require_both_archives_and_debug_flags(self):
        self.assertEqual(self.validate(), self.env)
        for field, val in [("A", "code.tar.gz"), ("CFLAGS", "-O2 -g"), ("CXXFLAGS", "-O0 -g0"),
                           ("USE", "amd64 X")]:
            with self.subTest(field=field), patch.dict(self.env, {field: val}), self.assertRaises(ValueError):
                self.validate()
        (self.root / "archives").write_text("code.tar.gz")
        with self.assertRaisesRegex(ValueError, "compile A"):
            self.validate()

    def test_installed_variant(self):
        self.validate()
        with self.assertRaisesRegex(ValueError, "replace a base package"):
            verify.settings(self.root, self.job, {stage.GL})
        for key in PIN:
            with self.subTest(key=key), patch.dict(self.installed["packages"][0], {key: "wrong"}):
                with self.assertRaises(ValueError):
                    self.validate()
        self.installed["packages"].append(dict(cpv="extra/unused-1", **PIN))
        with self.assertRaisesRegex(ValueError, "installed set"):
            self.validate()

    def test_reject_optimized_or_missing_debug_flags(self):
        for flags in ("-O0 -g -O2", "-O0 -g -g0", "-O0", "-g -Og"):
            data = ("] .debug_info PROGBITS 0 10 14\n(DW_TAG_compile_unit)\n"
                    f"DW_AT_producer : GNU C17 {flags}\n").encode()
            proc = subprocess.CompletedProcess([], 0, data, b"")
            with patch.object(subprocess, "run", return_value=proc), self.assertRaisesRegex(ValueError, "producer"):
                verify.gate.dwarf("unit.o")

    def test_output_matches_all_bytes(self):
        path = self.root / "elf"
        data = b"\x7fELF\x02\x01" + bytes(10) + b"\x03\x00>\x00payload"
        path.write_bytes(data)
        r = dict(output="elf", output_kind="dyn", output_size=len(data),
                 output_sha256=hashlib.sha256(data).hexdigest())
        with patch.object(subprocess, "check_output", return_value="] .debug_info PROGBITS"):
            self.assertEqual(verify.compare(r, path), r["output_sha256"])
        path.write_bytes(data[:-1] + b"!")
        with self.assertRaisesRegex(ValueError, "replay differs"):
            verify.compare(r, path)

    def test_output_units_exclude_unused_members(self):
        def output(*names):
            text = "".join(f"(DW_TAG_compile_unit)\nDW_AT_producer : {n}\n" for n in names)
            return subprocess.CompletedProcess([], 0, text.encode(), b"")

        inputs = [dict(sha256=key) for key in ("main", "unused")]
        objects = {k: dict(producers=[k]) for k in ("main", "unused")}
        args = self.root / "app", inputs[:1], inputs, objects
        with patch.object(subprocess, "run", return_value=output("main")):
            self.assertEqual(verify.output_units(*args), 1)
        for bad in (("unused",), ("main", "other")):
            with patch.object(subprocess, "run", return_value=output(*bad)), self.assertRaises(ValueError):
                verify.output_units(*args)

    def test_missing_or_duplicate_outputs(self):
        job = dict(shipped=["app"], tests=["test-app"])
        links = [dict(output="app"), dict(output="test-app")]
        verify.coverage(links, job)
        for bad in (links[:1], links[1:], links * 2):
            with self.assertRaisesRegex(ValueError, "missing or duplicate"):
                verify.coverage(bad, job)


@unittest.skipUnless(os.environ.get("W35_RESULTS"), "optional five-package audit")
class Completed(unittest.TestCase):
    def test_all(self):
        root = Path(os.environ["W35_RESULTS"])
        for cpv, counts in zip(stage.TARGETS, [(5, 0), (3, 0), (1, 0), (1, 0), (32, 5)], strict=True):
            with self.subTest(cpv=cpv):
                seed = cpv.replace("/", "__")
                job = json.loads((root / seed / "retry.json").read_bytes())
                dest = root / "recaptured" / seed
                report = json.loads((dest / "report.json").read_bytes())
                self.assertTrue(report["ok"])
                self.assertEqual(report["cpv"], cpv)
                self.assertEqual(report["linker"], verify.gate.LINKER)
                self.assertEqual((len(job["shipped"]), len(job["tests"])), counts)
                verify.coverage(report["links"], job)
                self.assertEqual(set(report["source_tools"]), set(job["support"]))
                self.assertEqual(report["binaries"], len(job["providers"]))
                self.assertEqual(sorted(report["effective"]["A"].split()),
                                 sorted(a["file"] for a in job["recipe"]["archives"]))
                for link in report["links"]:
                    self.assertTrue(link["objects"])
                    self.assertEqual(link["reference"], link["actual"])
                    self.assertEqual(link["exit"], 0)
                    self.assertGreater(link["linked_units"], 0)
                for obj in report["objects"].values():
                    self.assertGreater(obj["debug_info_bytes"], 0)
                    self.assertTrue(obj["producers"])
                    for producer in obj["producers"]:
                        words = producer.split()
                        self.assertEqual([x for x in words if x.startswith("-O")][-1], "-O0")
                        self.assertIn("-g", words)
                if cpv != stage.QT:
                    log = (dest / "build.log").read_text(errors="replace")
                    installs = [s for s in log.splitlines() if s.startswith(">>> Installing ")]

                    def index(pkg):
                        return next(i for i, line in enumerate(installs) if pkg in line)

                    for name in ("x11-libs/pango-", "x11-libs/cairo-", stage.MIME, stage.GLIB_TOOLS[1]):
                        self.assertLess(index(name), index("x11-libs/gtk+-"))
                    pixbuf, = [v for k, v in job["providers"].items() if k.startswith("x11-libs/gdk-pixbuf-")]
                    self.assertEqual("jpeg" in pixbuf["USE"].split(), cpv == stage.EOG)
                    self.assertIn("intltool-update: absent", log)
                    if cpv != stage.SHOT:
                        self.assertIn("itstool: /usr/bin/itstool", log)

    @unittest.skipUnless(os.environ.get("W35_CONTROL_CACHE"), "optional live negative replay")
    def test_corrupt_reference(self):
        seed = stage.SHOT.replace("/", "__")
        src = Path(os.environ["W35_RESULTS"]) / "recaptured" / seed / "capture.tar"
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            changed = work / "copy" / seed
            changed.mkdir(parents=True)
            count = 0
            with tarfile.open(src) as original, tarfile.open(changed / src.name, "w") as dest:
                for member in original:
                    data = original.extractfile(member) if member.isfile() else None
                    if "/links-bfd/" in member.name and member.name.endswith(".json"):
                        raw = data.read()
                        record = json.loads(raw)
                        if record["output"] == "src/gnome-screenshot":
                            raw = raw.replace(record["output_sha256"].encode(), b"0" * 64, 1)
                            count += 1
                        data = io.BytesIO(raw)
                    dest.addfile(member, data)
            self.assertEqual(count, 1)
            out = work / "result"
            command = ["bash", HERE / "run.sh", "--replay-from", changed.parent,
                       os.environ["W35_CONTROL_CACHE"], out, stage.SHOT]
            result = subprocess.run(command, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            dest = out / "recaptured" / seed
            self.assertFalse((dest / "report.json").exists())
            failed = json.loads((dest / "report.part").read_bytes())
            self.assertFalse(failed["ok"])
            self.assertIn("GNU BFD replay differs", failed["error"])


if __name__ == "__main__":
    unittest.main()
