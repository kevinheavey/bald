#!/usr/bin/env python3
"""Exercise the compiler inputs unique to GCC's own test suite."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import replay


class TestCompilerReplay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def needs_plugin(self, data):
        (self.root / "file").write_bytes(data)
        entry = {"path": "file", "sha256": hashlib.sha256(data).hexdigest()}
        return replay.has_gcc_lto_ir({"inputs": [entry], "cwd": "/"}, self.root)

    def test_llvm_plugin_bundle(self):
        plugin = self.root / "plugin"
        plugin.write_bytes(b"llvm plugin")
        lib = self.root / "some path"
        lib.write_bytes(b"library")
        listing = f"libLLVM.so.23 => {lib} (0x1234)\n/lib64/ld-linux.so.2 (0x4567)\n"
        with patch("replay.subprocess.check_output", return_value=listing):
            files = replay.plugin_files(plugin)
        self.assertEqual(files, {"LLVMgold.so": plugin, "libLLVM.so.23": lib})
        dest = self.root / "lib"
        dest.mkdir()
        replay.bundle_plugin(files, dest)
        replay.bundle_plugin(files, dest)
        self.assertEqual((dest / "LLVMgold.so").read_bytes(), b"llvm plugin")
        (dest / "libLLVM.so.23").write_bytes(b"linker version")
        with self.assertRaisesRegex(RuntimeError, "different versions"):
            replay.bundle_plugin(files, dest)

    def test_missing_llvm_library(self):
        with patch("replay.subprocess.check_output", return_value="libLLVM.so.23 => not found\n"):
            with self.assertRaisesRegex(RuntimeError, "unresolved"):
                replay.plugin_files(self.root / "plugin")

    def test_external_and_device_ir(self):
        reloc = b"\x7fELF" + bytes(12) + b"\x01\x00"
        for section in (b".gnu.lto_.opts", b".gnu.offload_lto_.profile.1"):
            with self.subTest(section=section):
                self.assertTrue(self.needs_plugin(reloc + section))
                self.assertTrue(self.needs_plugin(b"!<arch>\n" + reloc + section))

    def test_a_shared_library_or_marker_alone_does_not_run_lto(self):
        self.assertFalse(self.needs_plugin(b"\x7fELF" + bytes(12) + b"\x03\x00.gnu.offload_lto_.opts"))
        self.assertFalse(self.needs_plugin(b"\x7fELF" + bytes(12) + b"\x01\x00.gnu.offload_vars"))

    def test_lto_dump_files_need_a_directory_distinct_from_the_output(self):
        for prefix, directory in (("dir/outputs.", "work/dir"), ("other/", "work/other"),
                                  ("a b/c.", "work/a b"), ("/out/prog", "out")):
            with self.subTest(prefix=prefix):
                options = f"'-flto' '-fdump-rtl-final' '-dumpdir' '{prefix}'"
                replay.restore_gcc_dump_dir(self.root, "/work", options)
                self.assertTrue((self.root / directory).is_dir())
        self.assertFalse((self.root / "work/dir/outputs.").exists())

    def test_lto_dump_prefix_is_not_a_directory(self):
        replay.restore_gcc_dump_dir(self.root, "/work", "'-dumpdir' 'not/used' '-dumpdir' 'prog.'")
        replay.restore_gcc_dump_dir(self.root, "/work", "'-Dtitle=-dumpdir' '-g'")
        self.assertEqual(list(self.root.iterdir()), [])

    def test_lto_dump_directory_follows_guest_links(self):
        (self.root / "work").symlink_to("/build/gcc")
        replay.restore_gcc_dump_dir(self.root, "/work", "'-dumpdir' '../aux/results.'")
        self.assertTrue((self.root / "build/aux").is_dir())

    def test_hash_and_keep_a_success_after_a_recorded_failure(self):
        src = self.root / "probe.json"
        src.write_text(json.dumps({"args": ["-o", "probe"], "cwd": "/build", "flavor": "lld",
                                   "exit": 1, "output": "probe"}))
        args = SimpleNamespace(scratch=self.root, store=self.root, root_links=[], base=self.root,
                               linker="ref", timeout=10, compare_bytes=True, keep_outputs=self.root)

        def link(cmd, **kwargs):
            root = Path(cmd[cmd.index("--bind") + 1])
            (root / "build/probe").write_bytes(b"output")
            return subprocess.CompletedProcess(cmd, 0, stderr=b"")

        with patch.object(replay.subprocess, "run", link):
            result = replay.replay_one(args, self.root, ["ld.lld"], src)
        self.assertEqual(result["status"], "exit-mismatch")
        self.assertEqual(result["output_sha256"], hashlib.sha256(b"output").hexdigest())
        self.assertEqual(Path(result["kept"]).read_bytes(), b"output")

    def save(self):
        source = Path(__file__).with_name("test-one.sh").read_text()
        body = source[source.index("save_gcc_tools() {"):source.index("save_results() {")]
        return subprocess.run(
            ["bash", "-uc", body + 'rec=$1; save_gcc_tools "$2"', "sh", self.root / "out", self.root],
            text=True, capture_output=True,
        )

    def stage(self):
        here = self.root / "work/build/gcc"
        here.mkdir(parents=True)
        for tool in ("xgcc", "xg++", "lto-wrapper", "lto1", "cc1"):
            (here / tool).write_text(tool)
            (here / tool).chmod(0o755)
        return here

    def test_save_only_staged_programs_and_empty_test_directories(self):
        here = self.stage()
        (here / "testsuite/g++1").mkdir(parents=True)
        (here / "testsuite/g++1/large.sum").write_text("skip")
        (here.parent / "plugin").write_text("plugin")
        (here / "liblto_plugin.so").symlink_to("../plugin")
        result = self.save()
        self.assertEqual(result.returncode, 0, result.stderr)
        base = self.root / "out/gcc-root" / here.relative_to("/")
        self.assertEqual((base / "testsuite/g++1/../../xg++").read_text(), "xg++")
        self.assertTrue((base / "lto1").stat().st_mode & 0o111)
        self.assertEqual((base / "liblto_plugin.so").read_text(), "plugin")
        self.assertFalse((base / "liblto_plugin.so").is_symlink())
        self.assertFalse((base / "cc1").exists())
        self.assertFalse((base / "testsuite/g++1/large.sum").exists())

    def test_reject_tool_outside_the_build(self):
        here = self.stage()
        (self.root / "other").write_text("unrelated")
        (here / "liblto_plugin.so").symlink_to(self.root / "other")
        self.assertNotEqual(self.save().returncode, 0)

    def test_non_lto_build(self):
        result = self.save()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse((self.root / "out").exists())


if __name__ == "__main__":
    unittest.main()
