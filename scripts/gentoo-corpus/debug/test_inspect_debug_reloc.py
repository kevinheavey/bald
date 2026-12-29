"""Focused Linux x86-64 checks with GCC, binutils, pyelftools and zstandard."""

import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from elftools.common.exceptions import ELFRelocationError
from elftools.elf.elffile import ELFFile
import zstandard

import inspect_debug_reloc as review


class RelocReview(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.obj = self.compile("x", "__thread int x;")
        self.data = self.obj.read_bytes()

    def compile(self, name, source, *flags, language="c"):
        path = self.root / (name + ".o")
        subprocess.run(["gcc", "-g", "-O0", "-fPIC", *flags, "-x", language,
                        "-c", "-", "-o", path], input=source.encode(), check=True)
        return path

    def test_reproduce(self):
        with self.assertRaisesRegex(ELFRelocationError, "Unsupported relocation type: 21"):
            ELFFile(io.BytesIO(self.data)).get_dwarf_info(follow_links=False)
        result = review.inspect(self.data)
        self.assertEqual(result["classification"], "tls_reader_gap")
        self.assertEqual(result["cu_count"], 1)
        self.assertEqual(list(result["dtpoff32"].values()), ["x"])
        self.assertEqual(self.obj.read_bytes(), self.data)

    def test_dwarf4(self):
        obj = self.compile("old", "__thread int old;", "-gdwarf-4")
        result = review.inspect(obj.read_bytes())
        self.assertEqual(result["classification"], "tls_reader_gap")
        self.assertEqual(list(result["dtpoff32"].values()), ["old"])

    def test_multiple_units(self):
        other = self.compile("y", "thread_local int y;", language="c++")
        pair = self.root / "pair.o"
        subprocess.run(["ld", "-r", self.obj, other, "-o", pair], check=True)
        result = review.inspect(pair.read_bytes())
        self.assertEqual(result["cu_count"], 2)
        self.assertEqual(len(result["dtpoff32"]), 2)
        self.assertNotIn("C++", result["producers"][0])
        self.assertIn("C++", result["producers"][1])

    def test_compressed(self):
        source = "".join(f"__thread int v{i};" for i in range(64))
        data = self.compile("compressed", source, "-gz=zlib").read_bytes()
        info = ELFFile(io.BytesIO(data)).get_section_by_name(".debug_info")
        self.assertTrue(info.compressed)
        result = review.inspect(data)
        self.assertEqual(result["debug_info_bytes"], info["sh_size"])
        self.assertGreater(max(result["dtpoff32"]), info["sh_size"])
        self.assertEqual(len(result["dtpoff32"]), 64)

    def test_control(self):
        obj = self.compile("plain", "int plain;")
        self.assertEqual(review.inspect(obj.read_bytes())["classification"], "ordinary")

    def test_bad_inputs(self):
        for flag in ("-g0", "-O2"):
            with self.subTest(flag=flag), self.assertRaises(ValueError):
                review.inspect(self.compile("bad", "__thread int bad;", flag).read_bytes())
        with self.assertRaises(ValueError):
            review.inspect(self.data[:18] + b"\xb7" + self.data[19:])

    def test_mixed_and_misplaced(self):
        rels = ELFFile(io.BytesIO(self.data)).get_section_by_name(".rela.debug_info")
        for i, rel in enumerate(rels.iter_relocations()):
            pos = rels["sh_offset"] + 24 * i
            if rel["r_info_type"] == 21:
                tls = pos
                site = rel["r_offset"]
            else:
                other = pos
        for offset, value in [(other + 8, 99), (tls, site - 1), (tls + 16, 1)]:
            bad = bytearray(self.data)
            bad[offset] = value
            with self.subTest(offset=offset), self.assertRaises((ValueError, ELFRelocationError)):
                review.inspect(bad)

    def test_independent_reader_required(self):
        units, _ = review.readelf(self.data)
        for result in [([], []), (units, [review.WARNING, "another warning"])]:
            with patch.object(review, "readelf", return_value=result), self.assertRaises(ValueError):
                review.inspect(self.data)

    def test_store_and_cli(self):
        frame = zstandard.ZstdCompressor().compress
        blob = frame(self.data[:40]) + frame(self.data[40:])
        good = self.root / (hashlib.sha256(self.data).hexdigest() + ".zst")
        good.write_bytes(blob)
        bad = self.root / ("0" * 64 + ".zst")
        bad.write_bytes(blob)
        with self.assertRaises(ValueError):
            review.unpack(blob + frame(b"")[:-1])
        run = subprocess.run([sys.executable, review.__file__, bad, good],
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual([json.loads(line)["classification"] for line in run.stdout.splitlines()],
                         ["unresolved", "tls_reader_gap"])


if __name__ == "__main__":
    unittest.main()
