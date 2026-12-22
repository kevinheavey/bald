"""Regression tests for the generic LLD launcher in late-installed LLVM slots."""

from pathlib import Path
import os
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
SHIM = runpy.run_path(str(HERE / "ld-capture.py"))
LLVM22 = "/usr/lib/llvm/22/bin/lld"
ORIGINAL22 = "/usr/lib/llvm/22/corpus-bin/lld"
REFERENCE = "/usr/lib/llvm/23/corpus-bin/lld"
BALD = "/usr/lib/corpus/test-linker/ld.lld"


class Dispatch(unittest.TestCase):
    def invoke(self, mode, flavor, records=True, exists=True):
        args = ["-flavor", flavor, "--version"]
        with (patch.object(sys, "argv", [LLVM22, *args]),
              patch.dict(SHIM["main"].__globals__, read_mode=lambda: mode),
              patch.object(os.path, "isdir", return_value=records),
              patch.object(os.path, "isfile", return_value=exists),
              patch.object(os, "execv", side_effect=RuntimeError("exec")) as call):
            with self.assertRaisesRegex(RuntimeError, "^exec$"):
                SHIM["main"]()
        call.assert_called_once()
        self.assertEqual(call.call_args.args[1][1:], args)
        return call.call_args.args[0]

    def test_inactive(self):
        self.assertEqual(self.invoke(None, "gnu"), ORIGINAL22)
        self.assertEqual(self.invoke("test-lld", "gnu", records=False), ORIGINAL22)

    def test_non_elf(self):
        for flavor in ["link", "darwin", "wasm"]:
            self.assertEqual(self.invoke("test-lld", flavor), ORIGINAL22)
            self.assertEqual(self.invoke("lld", flavor), ORIGINAL22)

    def test_captured(self):
        self.assertEqual(self.invoke("lld", "gnu"), REFERENCE)
        self.assertEqual(self.invoke("bfd", "gnu"), REFERENCE)
        self.assertEqual(self.invoke("test-lld", "gnu"), BALD)
        self.assertEqual(self.invoke("test-bfd", "gnu"), BALD)

    def test_missing_driver(self):
        with self.assertRaisesRegex(SystemExit, "missing original LLD driver"):
            self.invoke("lld", "gnu", exists=False)

    def test_relative_alias(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "second").symlink_to(LLVM22)
            (root / "lld-22").symlink_to("second")
            self.assertEqual(SHIM["slot_driver"](str(root / "lld-22")), ORIGINAL22)


class Installation(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.llvm = self.root / "usr/lib/llvm"
        self.shim = self.root / "usr/lib/corpus/ld-capture"
        self.shim.parent.mkdir(parents=True)
        self.shim.write_text("test launcher")
        self.blocks = []
        for script in ["build-one.sh", "test-one.sh"]:
            data = (HERE / script).read_text()
            start = data.index("for driver in /usr/lib/llvm/")
            end = data.index("\ndone\n", start) + len("\ndone\n")
            self.blocks.append(data[start:end].replace("/usr/lib/", str(self.root) + "/usr/lib/"))
        self.assertEqual(*self.blocks)

    def test_install_once(self):
        for n in (22, 23):
            p = self.llvm / str(n) / "bin/lld"
            p.parent.mkdir(parents=True)
            p.write_text(str(n))
        alias = self.llvm / "21/bin/lld"
        alias.parent.mkdir(parents=True)
        alias.symlink_to("../../22/bin/lld")
        for code in self.blocks:
            subprocess.run(["bash", "-uc", code], check=True)
            for n in (22, 23):
                slot = self.llvm / str(n)
                self.assertEqual((slot / "corpus-bin/lld").read_text(), str(n))
                self.assertEqual((slot / "bin/lld").readlink(), self.shim)
            self.assertEqual(alias.readlink(), Path("../../22/bin/lld"))

    def test_stale_copy(self):
        slot = self.llvm / "22"
        for name in ["bin", "corpus-bin"]:
            (slot / name).mkdir(parents=True)
            (slot / name / "lld").write_text(name)
        proc = subprocess.run(["bash", "-uc", self.blocks[0]], capture_output=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"stale saved driver", proc.stderr)
        self.assertEqual((slot / "bin/lld").read_text(), "bin")
        self.assertEqual((slot / "corpus-bin/lld").read_text(), "corpus-bin")


if __name__ == "__main__":
    unittest.main()
