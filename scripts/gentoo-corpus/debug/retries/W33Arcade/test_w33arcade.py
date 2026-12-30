"""Offline regression tests for the five W33Arcade retries."""
import hashlib
import json
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import zstandard

import stage
import verify
from relink import named_link

ABE = "games-arcade/abe-1.1-r2"
METHANE = "games-arcade/methane-3.0.2"


class Arcade(unittest.TestCase):
    def test_scope_and_language(self):
        self.assertEqual(stage.PLANS.keys(), verify.EXPECTED.keys())
        self.assertEqual(len(stage.PLANS), 5)
        for cpv, digest in stage.PLANS.items():
            self.assertRegex(digest, "^[0-9a-f]{64}$")
            self.assertEqual(stage.flags(cpv), {
                "CFLAGS": "-O0 -g -pipe" + (" -std=gnu17" if cpv == ABE else ""),
                "CXXFLAGS": "-O0 -g -pipe" + (" -include unistd.h" if cpv == METHANE else ""),
            })

    def test_reject_inexact_or_duplicate_targets(self):
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / "plan"
            for bad in (["games-arcade/abe"], [ABE, ABE], [METHANE + "-r1"]):
                result = subprocess.run([sys.executable, "-B", stage.HERE / "stage.py", tmp,
                                         *bad, "--stage", dest], capture_output=True)
                self.assertEqual(result.returncode, 2)
                self.assertIn(b"distinct exact Arcade CPVs", result.stderr)
                self.assertFalse(dest.exists())

    def test_last_options(self):
        verify.debug_flags("GNU C23 -O2 -g -g3 -g -O0")
        for flags in ("-O0", "-g", "-O0 -g0", "-O0 -g -g0", "-O0 -g -ggdb0",
                      "-O0 -g -g3", "-O0 -g -O", "-O0 -g -Os", "-O0 -g -O2"):
            with self.subTest(flags=flags), self.assertRaises(ValueError):
                verify.debug_flags("GNU C23 " + flags)

    def test_named_game(self):
        record = dict(output="abe", cwd=f"/var/tmp/portage/{ABE}/work/abe-1.1/src",
                      exit=0, flavor="bfd", env={"EBUILD_PHASE": "compile"},
                      output_kind="dyn", depfile=True, output_size=42, output_sha256="a" * 64)
        probe = dict(record, output="conftest")
        self.assertEqual(named_link([probe, record], ABE), record)
        for records in ([probe], [record, record], [dict(record, exit=1)],
                        [dict(record, flavor="lld")], [dict(record, env={})],
                        [dict(record, env={"EBUILD_PHASE": "configure"})],
                        [dict(record, cwd="/tmp")], [dict(record, output_kind="rel")]):
            with self.subTest(records=records), self.assertRaises(ValueError):
                named_link(records, ABE)

    def test_static_archive(self):
        def member(name, data):
            return (f"{name:<48}{len(data):<10}".encode() + b"\x60\n" + data
                    + (b"\n" if len(data) % 2 else b""))

        archive = (b"!<arch>\n" + member("/", b"index") + member("//", b"filenames")
                   + member("/0", b"one") + member("two.o/", b"two"))
        self.assertEqual(list(verify.members(archive)), [b"one", b"two"])
        stamped = archive[:24] + b"1" + archive[25:]
        for bad in (b"!<thin>\n", stamped, archive[:-1], archive[:-2], archive[:-1] + b"!"):
            with self.assertRaises(ValueError):
                list(verify.members(bad))
        with self.assertRaises(ValueError):
            verify.object_producers(b"missing debug info", "lib.a")


class Metadata(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / "records").mkdir()
        self.plan = dict(cpv=ABE, use="amd64", base={}, objects={"libsdl": dict(md5="a", use="X")},
                         recipe={"archives": [dict(file="abe.png", sha256="1" * 64),
                                              dict(file="abe-1.1.tar.gz", sha256="2" * 64)]})
        self.effective = dict(stage.flags(ABE), A="abe-1.1.tar.gz abe.png",
                              CHOST="x86_64-pc-linux-gnu", LDFLAGS=verify.LDFLAGS, USE="amd64")
        self.provider = dict(cpv="libsdl", USE="X", BINPKGMD5="a")
        (self.root / "status").write_text("0\n")
        (self.root / "archives").write_text((self.effective["A"] + "\n") * 2)
        (self.root / "distfiles.sha256").write_text(
            "2" * 64 + "  abe-1.1.tar.gz\n" + "1" * 64 + "  abe.png\n")
        (self.root / "effective.json").write_text(json.dumps(self.effective))
        self.installed = self.root / "records/installed.json"
        self.vdb = dict(target=ABE, packages=[self.provider], input_owners={},
                        target_distfiles=["abe.png", "abe-1.1.tar.gz"])
        self.installed.write_text(json.dumps(self.vdb))

    def test_active_archives(self):
        self.assertEqual(verify.metadata(self.root, self.plan), (self.effective, {}))
        for raw in ("", "abe.png", "abe.png abe.png", "abe.png extra.tar.gz abe-1.1.tar.gz",
                    self.effective["A"] + "\nabe.png"):
            (self.root / "archives").write_text(raw)
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, "archive"):
                verify.metadata(self.root, self.plan)

    def test_changed_inputs(self):
        for filename, raw in (("distfiles.sha256", "0" * 64 + "  abe.png\n"), ("status", "1")):
            path = self.root / filename
            good = path.read_text()
            path.write_text(raw)
            with self.assertRaises(ValueError):
                verify.metadata(self.root, self.plan)
            path.write_text(good)
        self.installed.write_text(json.dumps(self.vdb | {"target_distfiles": ["abe.png"]}))
        with self.assertRaisesRegex(ValueError, "collected distfile"):
            verify.metadata(self.root, self.plan)
        with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
            verify.verify(self.installed, self.root / ABE.replace("/", "__"))

    def test_saved_environment(self):
        for key, value in (("A", "abe.png"), ("USE", "amd64 X"), ("CFLAGS", "-O0 -g -pipe"),
                           ("CXXFLAGS", "-O0 -g -pipe -O2"), ("LDFLAGS", "")):
            (self.root / "effective.json").write_text(json.dumps(self.effective | {key: value}))
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify.metadata(self.root, self.plan)

    def test_binary_identity(self):
        for changed in ({"BINPKGMD5": "b"}, {"USE": ""}, {"cpv": "libsdl2"}):
            self.installed.write_text(json.dumps(self.vdb | {"packages": [self.provider | changed]}))
            with self.assertRaisesRegex(ValueError, "provider"):
                verify.metadata(self.root, self.plan)

    def test_system_input_requires_a_pinned_provider(self):
        data = b"sample"
        digest = hashlib.sha256(data).hexdigest()
        blob = self.root / "store" / digest[:2] / (digest + ".zst")
        blob.parent.mkdir(parents=True)
        blob.write_bytes(zstandard.ZstdCompressor().compress(data))
        path = "/usr/lib64/libSDL.so"
        item = dict(path=path, size=len(data), sha256=digest)
        record = dict(cwd=f"/var/tmp/portage/{ABE}/work/src", inputs=[item], response_files=[])
        for owners in ({}, {path: "unknown/provider-1"}):
            with self.assertRaisesRegex(ValueError, "unresolved input"):
                verify.inputs(self.root, record, self.plan, owners)


@unittest.skipUnless("W33ARCADE_RUN" in os.environ, "set W33ARCADE_RUN to a completed full run")
class Captures(unittest.TestCase):
    def setUp(self):
        self.run_dir = Path(os.environ["W33ARCADE_RUN"]).resolve()

    def test_replay_and_libc_are_checked(self):
        seed = self.run_dir / ABE.replace("/", "__")
        src = self.run_dir / "recaptured" / seed.name
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve() / seed.name
            shutil.copytree(src, root, ignore=shutil.ignore_patterns("store", "hcache"))
            (root / "replay.sha256").write_text("0" * 64)
            with self.assertRaisesRegex(ValueError, "ELF/replay mismatch"):
                verify.verify(seed / "retry.json", root)
        with self.assertRaisesRegex(ValueError, "unexpected unit"):
            verify.linked(src / "final.elf", ABE, {"inputs": []})

    def test_five_retries(self):
        run = self.run_dir
        variants = set()
        for cpv in stage.PLANS:
            seed = run / cpv.replace("/", "__")
            with self.subTest(cpv=cpv):
                self.assertEqual((seed / "isolation").read_text().strip(), "none 0 0")
                self.assertEqual((seed / "worker.status").read_text().strip(), "0")
                result = verify.verify(seed / "retry.json", run / "recaptured" / seed.name)
                self.assertEqual(result, json.loads((seed / "evidence.json").read_bytes()))
                self.assertRegex(result["case_id"], "^[0-9a-f]{24}$")
                plan = json.loads((seed / "retry.json").read_bytes())
                self.assertEqual(plan["release_build_ok"], cpv not in (ABE, METHANE))
                self.assertEqual(len(plan["base"]), 25)
                for name, dep in plan["objects"].items():
                    variants.add((name, dep["md5"], dep["sha256"]))
        pins = (stage.HERE / "providers").read_text().splitlines()
        self.assertCountEqual(variants, [tuple(line.split()) for line in pins])


if __name__ == "__main__":
    unittest.main()
