"""Offline controls. Optionally audit a cache containing all five public indexes."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import stage
import verify

CACHE = None
if __name__ == "__main__" and len(sys.argv) == 2 and not sys.argv[1].startswith("-"):
    CACHE = Path(sys.argv.pop())
NEDIT = "app-editors/nedit-5.8"
IMLIB = "media-libs/imlib-1.9.15-r9"
TK = "media-sound/tk707-0.8-r2"
FOX = "x11-libs/fox-1.7.85"
KBDD = "x11-misc/kbdd-0.7.1"
FLAGS = "-O0 -g -pipe"
LOCK = stage.LOCK


class Controls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / "records/links-bfd").mkdir(parents=True)

    def fixture(self, cpv, c=FLAGS, cxx=FLAGS):
        job = LOCK["packages"][cpv]
        names = " ".join(reversed([Path(path).name for path in job["archives"]]))
        env = dict(A=names, CHOST="x86_64-pc-linux-gnu", USE=job["use"], CFLAGS=c,
                   CXXFLAGS=cxx, LDFLAGS=verify.gate.LDFLAGS)
        packages = [dict(cpv="x11-base/xorg-proto-2025.1", USE=LOCK["packages"][KBDD]["use"])]
        for name in job["dependencies"]:
            dep = LOCK["binaries"][name]
            packages.append(dict(cpv=name, USE=dep["use"], BINPKGMD5=dep["md5"]))
        (self.root / "records/installed.json").write_text(json.dumps(dict(target=cpv, packages=packages)))
        (self.root / "status").write_text("0\n")
        (self.root / "archives").write_text(names + "\n")
        (self.root / "effective.json").write_text(json.dumps(env))
        return env

    def test_scope(self):
        self.assertEqual(set(LOCK["packages"]), {NEDIT, IMLIB, TK, FOX, KBDD})
        self.assertEqual(set(verify.REQUIRED), set(LOCK["packages"]))
        self.assertEqual(sum(len(p["archives"]) for p in LOCK["packages"].values()), 8)
        self.assertEqual(len(LOCK["binaries"]), 29)
        self.assertEqual(set(LOCK["binaries"]),
                         {d for p in LOCK["packages"].values() for d in p["dependencies"]})
        for invalid in (["x11-libs/fox"], [TK, TK], ["../bad-1"]):
            proc = subprocess.run([sys.executable, "-B", stage.HERE / "stage.py", self.root,
                                   *invalid, "--stage", self.root / "no"], capture_output=True)
            self.assertEqual(proc.returncode, 2)
            self.assertIn(b"distinct exact", proc.stderr)

    def test_runner_only_allows_build_options(self):
        out = self.root / "output"
        for args in (["--fetch"], [TK, "--baseline"], ["--help"]):
            proc = subprocess.run(["bash", stage.HERE / "run.sh", self.root, out, *args],
                                  capture_output=True)
            self.assertEqual(proc.returncode, 2)
            self.assertIn(b"expected exact CPV", proc.stderr)
            self.assertFalse(out.exists())

    def test_cache_is_offline_and_checks_both_digests(self):
        path = self.root / "object"
        sha = hashlib.sha256(b"good").hexdigest()
        with patch.object(stage.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "missing"):
                stage.obtain(path, "", sha, False)
            path.write_bytes(b"good")
            self.assertEqual(stage.obtain(path, "", sha, False), path)
            with self.assertRaisesRegex(ValueError, "md5"):
                stage.obtain(path, "", sha, False, dict(md5="0" * 32))
            path.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "sha256"):
                stage.obtain(path, "", sha, False)
            run.assert_not_called()

    def test_compile_a(self):
        env = self.fixture(NEDIT)
        self.assertEqual(verify.settings(self.root, NEDIT), env)
        for wrong in ("", "nedit-5.8-src.tar.gz", "nedit.png.xz nedit.png.xz",
                      env["A"] + " " + stage.PROTO):
            (self.root / "effective.json").write_text(json.dumps(env))
            (self.root / "archives").write_text(wrong)
            with self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, NEDIT)
            (self.root / "effective.json").write_text(json.dumps(dict(env, A=wrong)))
            with self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, NEDIT)

    def test_binary_identity(self):
        self.fixture(KBDD, FLAGS + " -std=gnu17")
        path = self.root / "records/installed.json"
        data = path.read_text()
        for field in ("USE", "BINPKGMD5"):
            installed = json.loads(data)
            installed["packages"][1][field] = "wrong"
            path.write_text(json.dumps(installed))
            with self.assertRaisesRegex(ValueError, "installed dependency"):
                verify.settings(self.root, KBDD)

    def test_exact_language_flags(self):
        for cpv, extra in ((TK, " -std=gnu17"), (KBDD, " -std=gnu17"), (IMLIB, " -g3")):
            env = self.fixture(cpv, FLAGS + extra)
            self.assertEqual(verify.settings(self.root, cpv), env)
            self.fixture(cpv, FLAGS + extra, FLAGS + extra)
            with self.assertRaisesRegex(ValueError, "CXXFLAGS"):
                verify.settings(self.root, cpv)
            self.fixture(cpv)
            with self.assertRaisesRegex(ValueError, "CFLAGS"):
                verify.settings(self.root, cpv)
            verify.settings(self.root, cpv, baseline=True)
        flags = FLAGS + " -fno-strict-aliasing"
        self.fixture(FOX, flags, flags)
        verify.settings(self.root, FOX)
        self.fixture(FOX, flags, flags + " -O2")
        with self.assertRaisesRegex(ValueError, "CXXFLAGS"):
            verify.settings(self.root, FOX)

    def test_probes_and_build_failure(self):
        self.fixture(TK, FLAGS + " -std=gnu17")
        probe = dict(cwd="/var/tmp/portage/" + TK + "/work", output="tk707bin",
                     env={"EBUILD_PHASE": "configure"}, flavor="bfd", exit=0)
        (self.root / "records/links-bfd/1.json").write_text(json.dumps(probe))
        with self.assertRaisesRegex(ValueError, "missing required links"):
            verify.verify(self.root, TK, self.root)
        (self.root / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "build failed"):
            verify.verify(self.root, TK, self.root)

    def test_final_producer(self):
        sample = b"[ 1] .debug_info PROGBITS 00 00 27\n(DW_TAG_compile_unit)\nDW_AT_producer : GNU C "
        with patch.object(verify.gate.subprocess, "run") as read:
            read.return_value.stderr = b""
            read.return_value.stdout = sample + b"-O2 -g -O0"
            self.assertEqual(verify.gate.dwarf("x.o")[0], 39)
            for flags in (b"-O0 -g -O2", b"-g -O0 -O", b"-O0 -g -g0", b"-O0", b"-g"):
                read.return_value.stdout = sample + flags
                with self.assertRaisesRegex(ValueError, "non-debug"):
                    verify.gate.dwarf("x.o")
            read.return_value.stdout = b""
            with self.assertRaisesRegex(ValueError, "missing"):
                verify.gate.dwarf("snprintf.o")

    def test_verify_stored_object(self):
        self.fixture(KBDD, FLAGS + " -std=gnu17")
        data = b"\x7fELF\2\1" + bytes(10) + b"\1\0>\0"
        digest = hashlib.sha256(data).hexdigest()
        blob = self.root / "store" / digest[:2] / (digest + ".zst")
        blob.parent.mkdir(parents=True)
        blob.write_bytes(data)
        record = dict(cwd=f"/var/tmp/portage/{KBDD}/work", output="kbdd", output_kind="dyn",
                      output_sha256="a" * 64, output_size=42, env={"EBUILD_PHASE": "compile"},
                      flavor="bfd", exit=0, depfile=True, args=["kbdd.o"],
                      inputs=[dict(path="kbdd.o", sha256=digest, size=len(data))])
        (self.root / "records/links-bfd/1.json").write_text(json.dumps(record))
        with patch.object(verify.replay, "unpack", shutil.copyfile), patch.object(verify.gate, "dwarf") as read:
            read.return_value = (39, ["GNU C17 -O0 -g -std=gnu17"])
            result = verify.verify(self.root, KBDD, self.root)
            self.assertEqual(set(result["objects"]), {digest})
            for wrong in ("GNU C17 -O0 -std=gnu17 -g3", "GNU C23 -O0 -g"):
                read.return_value = (39, [wrong])
                with self.assertRaisesRegex(ValueError, "wrong producer"):
                    verify.verify(self.root, KBDD, self.root)
            blob.write_bytes(data + b"changed")
            with self.assertRaisesRegex(ValueError, "corrupt store"):
                verify.verify(self.root, KBDD, self.root)

    def test_reject_thin_archive(self):
        path = self.root / "library"
        path.write_bytes(b"!<thin>\n")
        with self.assertRaisesRegex(ValueError, "regular archive"):
            verify.archive_members(path)


if CACHE:
    class PublicInputs(unittest.TestCase):
        def test_release_join(self):
            import lock
            self.assertEqual(lock.generate(CACHE), LOCK)

        def test_stage(self):
            with tempfile.TemporaryDirectory() as tmp, patch.object(stage.subprocess, "run") as run:
                out = Path(tmp) / "plan"
                stage.prepare(CACHE, LOCK["packages"], out)
                run.assert_not_called()
                for cpv, job in LOCK["packages"].items():
                    seed = out / cpv.replace("/", "__")
                    self.assertEqual((seed / "packages").read_text().strip(), cpv)
                    self.assertEqual((seed / "nedit-no-run.patch").exists(), cpv == NEDIT)
                    self.assertEqual((seed / "target.env").exists(), cpv in {IMLIB, TK, KBDD})
                    for name, sha in job["archives"].items():
                        stage.check(seed / "distfiles" / Path(name).name, sha)
                    for dep in job["dependencies"]:
                        stage.check(seed / "binpkgs" / (dep + ".gpkg.tar"), LOCK["binaries"][dep]["sha256"])


if __name__ == "__main__":
    unittest.main()
