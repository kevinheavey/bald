"""Offline fixtures and optional independent checks of a complete W33 run."""

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import gtk_widgets as widgets
import verify_widgets as verify

KASUMI = "app-dicts/kasumi-2.7"
GTK = "x11-libs/gtk+-3.24.52"
# Accepted links, distinct direct objects, primary object count and a provider.
EXPECTED = {
    KASUMI: (1, 10, 10, "app-i18n/anthy-unicode-1.0.0.20260213"),
    "media-gfx/viewnior-1.8_p20210825": (1, 17, 17, "media-gfx/exiv2-0.28.9"),
    "x11-libs/goocanvas-3.0.0": (2, 20, 19, "x11-libs/cairo-1.18.4-r1"),
    "x11-libs/libwnck-43.3": (11, 31, 21, "x11-libs/libXres-1.2.3"),
    "x11-misc/xsensors-0.80": (1, 4, 4, "sys-apps/lm-sensors-3.6.2"),
}
RUN = None
if __name__ == "__main__" and len(sys.argv) == 3 and sys.argv[1] == "--run":
    RUN = Path(sys.argv[2]).resolve(strict=True)
    sys.argv[1:] = []


class LockTests(unittest.TestCase):
    def test_offline_miss_and_corruption_never_fetch(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(widgets.subprocess, "run") as run:
            path = Path(tmp) / "archive"
            sha = hashlib.sha256(b"example").hexdigest()
            with self.assertRaises(FileNotFoundError):
                widgets.fetch(path, "", sha, False)
            path.write_bytes(b"example")
            self.assertEqual(widgets.fetch(path, "", sha, False), path)
            path.write_bytes(b"other")
            for online in (True, False):
                with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                    widgets.fetch(path, "", sha, online)
            run.assert_not_called()

    def test_wrong_build_and_substitution(self):
        donor = "app-arch/file-roller-44.7"
        sha = widgets.PINS["binaries"][GTK]
        job = widgets.TARGETS[KASUMI]
        fields = dict(USE="X", BINPKGMD5="a" * 32, SLOT="3", BUILD_TIME="123")
        package = dict(build_ok=True, deps_exit=0, tree_commit=widgets.release.TREE,
                       use=job["use"], ldflags=widgets.LDFLAGS, package_use="",
                       dependencies=json.dumps([[GTK, fields]]))
        row = dict(base_sha256=widgets.release.DIGESTS["base.tar"], equal_use_substitutions=[],
                   outputs=[{"path": "/usr/bin/kasumi"}],
                   dependencies=[dict(cpv=GTK, use="X", sha256=sha)])
        with patch.multiple(widgets, TARGETS={KASUMI: job}, DONORS={GTK: donor},
                            PINS=dict(binaries={GTK: sha}, support={})):
            packages = {KASUMI: package, donor: package}
            runtime = {KASUMI: dict(row, dependencies=[]), donor: row}
            self.assertEqual(widgets.join(packages, runtime)[1], {GTK: fields})
            for key in fields:
                wrong = json.dumps([[GTK, fields | {key: "other"}]])
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "wrong variant"):
                    widgets.join(packages | {donor: dict(package, dependencies=wrong)}, runtime)
            for bad in [dict(row, equal_use_substitutions=[GTK]), dict(row, base_sha256="0" * 64)]:
                with self.assertRaisesRegex(ValueError, "wrong runtime"):
                    widgets.join(packages, runtime | {donor: bad})


class CaptureTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name).resolve()
        self.job = widgets.TARGETS[KASUMI]
        self.filename = self.job["file"]
        (root / "records/links-bfd").mkdir(parents=True)
        (root / "providers.json").write_text("{}")
        (root / "records/installed.json").write_text(json.dumps(dict(
            target=KASUMI, target_distfiles=[self.filename], packages=[], input_owners={})))
        (root / "status").write_text("0")
        (root / "archives").write_text(self.filename + "\n")
        (root / "archive.sha256").write_text(self.job["sha256"] + "  " + self.filename + "\n")
        self.env = dict(A=self.filename, USE=self.job["use"], CHOST="x86_64-pc-linux-gnu",
                        CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe", LDFLAGS=widgets.LDFLAGS)
        (root / "effective.json").write_text(json.dumps(self.env))

    def test_compile_observations(self):
        path = self.root / "archives"
        path.write_text((self.filename + "\n") * 2)
        self.assertEqual(verify.settings(self.root, KASUMI)[0], self.env)
        for value in ("", "other", self.filename + " other", self.filename + "\nother"):
            path.write_text(value)
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "compile A"):
                verify.settings(self.root, KASUMI)

    def test_effective_settings(self):
        for key, value in self.env.items():
            (self.root / "effective.json").write_text(json.dumps(self.env | {key: value + " -O2"}))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, key):
                verify.settings(self.root, KASUMI)

    def test_guest_archive_hash(self):
        (self.root / "archive.sha256").write_text("0" * 64 + "  " + self.filename)
        with self.assertRaisesRegex(ValueError, "guest distfile"):
            verify.settings(self.root, KASUMI)

    def test_library_substitution(self):
        path = "/usr/lib64/libgtk-3.so"
        real = path + ".0.2420.32"
        record = {"inputs": [dict(path=path, real=real, sha256="a" * 64)]}
        layers = {real: (GTK, "a" * 64)}
        self.assertEqual(verify.layer_inputs(record, {real: GTK}, layers), {path: GTK})
        with self.assertRaisesRegex(ValueError, "wrong library owner"):
            verify.layer_inputs(record, {path: "other"}, layers)
        for bad in ({}, {real: (GTK, "b" * 64)}):
            with self.assertRaisesRegex(ValueError, "unmatched library"):
                verify.layer_inputs(record, {}, bad)

    def test_merged_usr_libm(self):
        path = "/usr/lib64/libm.so.6"
        item = dict(path=path, sha256=verify.LIBM_SHA256)
        self.assertEqual(verify.layer_inputs({"inputs": [item]}, {}, {}), {})
        item["sha256"] = "f" * 64
        with self.assertRaisesRegex(ValueError, "wrong base libm"):
            verify.layer_inputs({"inputs": [item]}, {}, {})

    def test_installed_identity(self):
        fields = dict(USE="X amd64", BINPKGMD5="a" * 32, SLOT="3", BUILD_TIME="123")
        info = dict(fields, cpv=GTK)
        verify.providers({GTK: fields}, [dict(info, USE="amd64 X")])
        for key in fields:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "installed binary"):
                verify.providers({GTK: fields}, [info | {key: "other"}])

    def test_final_elf_matches_input_units(self):
        elf = self.root / "final.elf"
        elf.write_bytes(b"example")
        link = dict(sha256=hashlib.sha256(elf.read_bytes()).hexdigest(), direct=[{"sha256": "obj"}])
        objects = {"obj": {"producers": ["gcc -g -O0"]}}
        with patch.object(verify.gate, "dwarf", return_value=(1, ["gcc -g -O0"])):
            self.assertEqual(verify.final_elf(self.root, link, objects)["debug_info_bytes"], 1)
            with self.assertRaisesRegex(ValueError, "producer mismatch"):
                verify.final_elf(self.root, dict(link, direct=link["direct"] * 2), objects)
        elf.write_bytes(b"other")
        with self.assertRaisesRegex(ValueError, "wrong final ELF"):
            verify.final_elf(self.root, link, objects)

    def test_probe_only(self):
        record = dict(cwd="/var/tmp/portage/" + KASUMI + "/work", flavor="bfd", exit=0,
                      env={"EBUILD_PHASE": "configure"}, output="kasumi")
        (self.root / "records/links-bfd/one.json").write_text(json.dumps(record))
        with patch.object(verify, "check"), self.assertRaisesRegex(ValueError, "primary output"):
            verify.verify(self.root, self.root, KASUMI)

    def test_final_optimization(self):
        prefix = (b"[ 1] .debug_info PROGBITS 0 0 12\n(DW_TAG_compile_unit)\n"
                  b"DW_AT_producer : GNU C23 16.2.1 ")
        with patch.object(verify.gate.subprocess, "run") as run:
            run.return_value.stderr = b""
            run.return_value.stdout = prefix + b"-g -O2 -O0"
            self.assertEqual(verify.gate.dwarf("fixture.o")[0], 18)
            for bad in (b"-g -O0 -O", b"-g -O0 -O2", b"-g -g0 -O0", b"-g", b"-O0"):
                run.return_value.stdout = prefix + bad
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    verify.gate.dwarf("fixture.o")


@unittest.skipUnless(RUN, "pass --run DIR to check a completed Docker run")
class CompletedRun(unittest.TestCase):
    def test_all_five_captures(self):
        import producer_gate

        roots = RUN / "recaptured"
        self.assertEqual({p.name.replace("__", "/", 1) for p in roots.iterdir()}, set(widgets.TARGETS))
        self.assertEqual(set(EXPECTED), set(widgets.TARGETS))
        for cpv, (links, objects, primary, provider) in EXPECTED.items():
            tag = cpv.replace("/", "__")
            with self.subTest(cpv=cpv):
                result = verify.verify(roots / tag, RUN / "seeds" / tag, cpv)
                self.assertEqual(result, json.loads((RUN / "evidence" / (tag + ".json")).read_bytes()))
                main, = [link for link in result["links"] if link["primary"]]
                self.assertEqual((len(result["links"]), len(result["objects"]), len(main["direct"])),
                                 (links, objects, primary))
                self.assertIn(provider, main["layer_owners"].values())
                self.assertGreater(result["final"]["debug_info_bytes"], 0)
                other = producer_gate.run(roots / tag)
                self.assertTrue(other["passed"])
                self.assertEqual(result["objects"], other["objects"])
                self.assertEqual({link["capture_sha256"] for link in result["links"]},
                                 {case["capture_sha256"] for case in other["cases"].values()})


if __name__ == "__main__":
    unittest.main()
