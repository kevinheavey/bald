"""W33GtkDesktop offline controls. No downloads, container or application needed."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import lock
import stage
import verify
from recipe import DAEMON

BATTERY = "x11-misc/cbatticon-1.6.13"
GIGOLO = "x11-misc/gigolo-0.6.0-r1"
OBCONF = "x11-misc/obconf-2.0.4_p20150213-r2"
PANGO = "x11-libs/pango-1.58.2"


class GtkDesktop(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.links = self.root / "records/links-bfd"
        self.links.mkdir(parents=True)

    def save(self, name, data):
        (self.root / name).write_text(json.dumps(data))

    def fixture(self, cpv=BATTERY):
        job = stage.TARGETS[cpv]
        archive = Path(job["archive"]).name
        (self.root / "status").write_text("0\n")
        (self.root / "archives").write_text(archive + "\n")
        (self.root / "archive.sha256").write_text(f"{job['sha256']}  {archive}\n")
        self.env = dict(A=archive, USE=job["use"], CHOST="x86_64-pc-linux-gnu", RESTRICT="",
                        CFLAGS=job["flags"], CXXFLAGS=job["flags"], LDFLAGS=verify.gate.LDFLAGS)
        self.save("effective.json", self.env)
        self.installed = dict(target=cpv, packages=[
            dict(cpv=name, USE=d["use"], BINPKGMD5=d["md5"], SLOT=d["slot"], BUILD_TIME=d["build_time"])
            for name, d in stage.binaries(cpv).items()
        ] + [dict(cpv=name, USE=stage.LOCK["built"][name]) for name in stage.support(cpv)])
        self.save("records/installed.json", self.installed)

    def test_exact_scope_and_variants(self):
        self.assertEqual(set(stage.TARGETS), {BATTERY, GIGOLO, OBCONF, DAEMON,
                                               "app-admin/gtkdiskfree-2.0.4_p20200224-r3"})
        self.assertEqual(sum(len(job["objects"]) for job in stage.TARGETS.values()), 47)
        for cpv in stage.TARGETS:
            self.fixture(cpv)
            self.assertEqual(verify.settings(self.root, cpv), self.env)
            deps = stage.binaries(cpv)
            self.assertEqual(len(deps), 35 if cpv == OBCONF else 28)
            self.assertEqual("X" in deps[PANGO]["use"].split(), cpv == OBCONF)
            for library in ("x11-libs/libSM-1.2.6", "x11-libs/libICE-1.1.2"):
                self.assertEqual(library in deps, cpv == OBCONF)
            self.assertEqual("dev-util/gdbus-codegen-2.88.4" in stage.support(cpv), cpv == DAEMON)
        for bad in ([BATTERY, BATTERY], ["x11-misc/cbatticon-1.6.12"]):
            result = subprocess.run([sys.executable, "-B", stage.__file__, self.root, *bad,
                                     "--stage", self.root / "out"], capture_output=True)
            self.assertEqual(result.returncode, 2)
            self.assertIn(b"exact W33GtkDesktop", result.stderr)
        self.assertFalse((self.root / "out").exists())

    def test_release_link_audit(self):
        item = dict(path="/usr/lib64/libSM.so", sha256="a" * 64, size=123)
        row = dict(cwd="/work", output="src/obconf", output_kind="dyn",
                   args=["-lSM", "-lICE", "-plugin-opt=-fresolution=/temp/ccA1b2c3.res"],
                   inputs=[item, dict(path="obconf.o")])
        actual = row | dict(args=["-lSM", "-lICE", "-plugin-opt=-fresolution=/temp/cc9zyx74.res"],
                            inputs=[item | dict(path="/usr/lib/../lib64/libSM.so"),
                                    item | dict(path="/usr/lib64/libextra.so")])
        self.assertEqual(lock.audit_link(row, actual), 1)
        with self.assertRaisesRegex(ValueError, "command differs"):
            lock.audit_link(row, actual | dict(args=actual["args"][1:]))
        for bad in ([], [item | dict(sha256="b" * 64)], [item | dict(size=124)]):
            with self.assertRaisesRegex(ValueError, "system input"):
                lock.audit_link(row, actual | dict(inputs=bad))

    def test_offline_cache_rejects_missing_and_corrupt(self):
        with patch.object(subprocess, "run") as run:
            with self.assertRaises(FileNotFoundError):
                stage.prepare(self.root, [BATTERY], self.root / "out")
            (self.root / "SHA256SUMS").write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                stage.prepare(self.root, [BATTERY], self.root / "out")
            run.assert_not_called()

    def test_compile_observations_and_effective_a(self):
        self.fixture()
        a = self.env["A"]
        for observed in ("", "other.tar", a + "\nsecond.tar", a + " " + a):
            (self.root / "archives").write_text(observed)
            with self.subTest(observed=observed), self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, BATTERY)
        (self.root / "archives").write_text(a + "\n" + a + "\n")
        verify.settings(self.root, BATTERY)
        self.save("effective.json", self.env | dict(A="other.tar"))
        with self.assertRaisesRegex(ValueError, "compile A"):
            verify.settings(self.root, BATTERY)

    def test_post_compile_archive_bytes(self):
        self.fixture()
        (self.root / "archive.sha256").write_text("0" * 64 + "  " + self.env["A"] + "\n")
        with self.assertRaisesRegex(ValueError, "source archive hash"):
            verify.settings(self.root, BATTERY)

    def test_gigolo_flags_and_use(self):
        self.fixture(GIGOLO)
        self.assertEqual(self.env["CFLAGS"], "-O0 -g -pipe -DGENTOO_GTK_HIDE_X11")
        for key, bad in [("CFLAGS", verify.gate.DEFAULT), ("CXXFLAGS", self.env["CXXFLAGS"] + " -O2"),
                         ("LDFLAGS", ""), ("USE", self.env["USE"] + " X")]:
            self.save("effective.json", self.env | {key: bad})
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                verify.settings(self.root, GIGOLO)

    def test_dependency_checks(self):
        for key, other in [("BINPKGMD5", "md5"), ("USE", "use")]:
            self.fixture(OBCONF)
            pango = next(p for p in self.installed["packages"] if p["cpv"] == PANGO)
            pango[key] = stage.binaries(BATTERY)[PANGO][other]
            self.save("records/installed.json", self.installed)
            with self.assertRaisesRegex(ValueError, "pango"):
                verify.settings(self.root, OBCONF)
        self.fixture(DAEMON)
        self.installed["packages"].pop()
        self.save("records/installed.json", self.installed)
        with self.assertRaisesRegex(ValueError, "gdbus-codegen"):
            verify.settings(self.root, DAEMON)

    def test_only_the_complete_final_link(self):
        self.fixture()
        link = dict(cwd=f"/var/tmp/portage/{BATTERY}/work/cbatticon", env=dict(EBUILD_PHASE="compile"),
                    output="cbatticon", output_kind="dyn", exit=0, depfile=True,
                    flavor="bfd", output_size=123, output_sha256="a" * 64)
        self.save(self.links / "probe.json", link | dict(output="conftest"))
        self.save(self.links / "final.json", link | dict(exit=1))
        with self.assertRaisesRegex(ValueError, "missing final"):
            verify.verify(self.root, BATTERY)
        self.save(self.links / "final.json", link | dict(output="helper"))
        with self.assertRaisesRegex(ValueError, "unexpected package link"):
            verify.verify(self.root, BATTERY)
        self.save(self.links / "final.json", link)
        with patch.object(verify.gate, "inspect_inputs", return_value=[{"path": "other.o"}]):
            with self.assertRaisesRegex(ValueError, "wrong direct objects"):
                verify.verify(self.root, BATTERY)
        (self.root / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "build failed"):
            verify.verify(self.root, BATTERY)

    def test_producer_overrides_and_store_integrity(self):
        self.fixture()
        obj = b"\x7fELF\x02\x01" + bytes(10) + b"\x01\x00>\x00"
        sha = hashlib.sha256(obj).hexdigest()
        blob = self.root / "store" / sha[:2] / (sha + ".zst")
        blob.parent.mkdir(parents=True)
        blob.write_bytes(obj)
        self.save(self.links / "final.json", dict(
            cwd=f"/var/tmp/portage/{BATTERY}/work/cbatticon", env=dict(EBUILD_PHASE="compile"),
            output="cbatticon", output_kind="dyn", exit=0, depfile=True, flavor="bfd",
            output_size=123, output_sha256="a" * 64, args=["cbatticon.o"],
            inputs=[dict(path="cbatticon.o", size=len(obj), sha256=sha)]))
        with patch.object(verify.replay, "unpack", side_effect=lambda a, b: b.write_bytes(a.read_bytes())), \
             patch.object(subprocess, "run") as readelf:
            for flags in ("-g -O0 -O", "-g -O0 -Os", "-g -O0 -g0", "-O0 -g3",
                          "-g -O0 -g1", "-g", "-O2 -g -O0"):
                data = f"] .debug_info PROGBITS 00 00 12\n(DW_TAG_compile_unit)\nDW_AT_producer : GNU C {flags}\n"
                readelf.return_value = subprocess.CompletedProcess([], 0, data.encode(), b"")
                with self.subTest(flags=flags):
                    if flags == "-O2 -g -O0":
                        self.assertEqual(set(verify.verify(self.root, BATTERY)["objects"]), {sha})
                    else:
                        with self.assertRaises(ValueError):
                            verify.verify(self.root, BATTERY)
            blob.write_bytes(b"corrupt")
            with self.assertRaisesRegex(ValueError, "corrupt store"):
                verify.verify(self.root, BATTERY)


if __name__ == "__main__":
    unittest.main()
