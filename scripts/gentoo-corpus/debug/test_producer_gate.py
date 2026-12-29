"""Offline regression examples for producer_gate.py. Requires GCC and GNU binutils."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import zstandard

import pack
import producer_gate as gate
import validate


class ProducerGate(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.capture = self.root / "cat__tiny-1"
        self.links = self.capture / "records/links-bfd"
        self.links.mkdir(parents=True)
        self.store = self.capture / "store"

    def compile(self, name, *flags):
        path = self.root / (name + ".o")
        subprocess.run(["gcc", "-c", "-x", "c", "-", *flags, "-o", path],
                       input=f"int {name};", text=True, check=True)
        return path

    def record(self, path):
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        blob = self.store / digest[:2] / (digest + ".zst")
        blob.parent.mkdir(parents=True, exist_ok=True)
        compress = zstandard.ZstdCompressor().compress
        blob.write_bytes(compress(data[:3]) + compress(data[3:]))
        item = dict(path=path.name, sha256=digest, size=len(data))
        record = dict(inputs=[item, {"path": "/usr/lib/crt1.o"}], cwd="/build",
                      response_files=[{"path": "args"}], exit=0, output_kind="exec", output="tiny")
        for n in range(2):
            (self.links / f"{n}.json").write_text(json.dumps(dict(record, output=f"tiny{n}")))
        return item, blob

    def test_deduplicate_and_compare(self):
        path = self.compile("good", "-g", "-O2", "-O0")
        item, _ = self.record(path)
        with patch.object(gate, "load_object", wraps=gate.load_object) as load:
            report = gate.run(self.root)
            load.assert_called_once()
        self.assertTrue(report["passed"], report)
        self.assertEqual(len(report["cases"]), 2)
        digest = item["sha256"]
        obj = report["objects"][digest]
        packed = pack.inspect_object(self.store, digest, item["size"])
        self.assertEqual((obj["debug_info_bytes"], obj["producers"]), validate.dwarf(path.read_bytes()))
        self.assertEqual((packed["count"], packed["producers"]), validate.dwarf(path.read_bytes()))

    def test_fetchlog_override(self):
        self.record(self.compile("fetchlog", "-g", "-O0", "-O"))
        with patch.object(gate, "inspect", wraps=gate.inspect) as inspect:
            report = gate.run(self.capture)
            inspect.assert_called_once()
        self.assertFalse(report["passed"])
        for case in report["cases"].values():
            self.assertIn("final optimization -O", case["errors"][0]["error"])

    def test_all_units(self):
        good = self.compile("first", "-g", "-O0")
        bad = self.compile("second", "-g", "-O0", "-Os")
        combined = self.root / "combined.o"
        subprocess.run(["ld.bfd", "-r", good, bad, "-o", combined], check=True)
        with self.assertRaisesRegex(ValueError, "final optimization"):
            gate.inspect(combined.read_bytes())

    def test_missing_debug(self):
        with self.assertRaisesRegex(ValueError, "debug_info"):
            gate.inspect(self.compile("plain", "-O0").read_bytes())

    def test_duplicate_producer_attributes(self):
        # DWARF 4, abbreviation 1, compile unit with two inline producer strings.
        assembly = r"""
.section .debug_abbrev,"",@progbits
.byte 1, 0x11, 0, 0x25, 8, 0x25, 8, 0, 0, 0
.section .debug_info,"",@progbits
.long end - header
header:
.short 4
.long 0
.byte 8, 1
.asciz "GNU C -g -O2"
.asciz "GNU C -g -O0"
end:
"""
        path = self.root / "duplicate.o"
        subprocess.run(["as", "-o", path], input=assembly, text=True, check=True)
        with self.assertRaisesRegex(ValueError, "ambiguous CU producer"):
            gate.inspect(path.read_bytes())

    def test_ambiguous_flags(self):
        for flags in ("", "-g", "-O0", "-g -O0 -Og", "-g -O0 -O", "-g -O0 -Ofast",
                      "-g -O0 -g0", "-g -O00", "-g -O0\nanother -g -O0", "-g -O0 -O2: -O0"):
            with self.subTest(flags=flags), self.assertRaises(ValueError):
                gate.check_producer("GNU C " + flags)
        gate.check_producer("GNU C -g -O2 -O0 -foffload-options=-O3")

    def test_approval_owner_and_shared_store(self):
        item, _ = self.record(self.compile("local", "-g", "-O0"))
        digest = pack.file_hash(self.links / "0.json")
        owners = {item["path"]: "cat/tiny-1", "/usr/lib/crt1.o": "sys/glibc-1"}
        package = {"approved": {digest: {"input_owners": owners}}}
        approval = {"packages": {"cat/tiny-1": package}}
        shared = self.store.rename(self.root / "shared")
        report = gate.run(self.root, shared, approval)
        self.assertTrue(report["passed"], report)
        self.assertEqual(len(report["cases"]), 1)
        owners[item["path"]] = "sys/glibc-1"
        self.assertFalse(gate.run(self.root, shared, approval)["passed"])

    def test_corrupt_store(self):
        item, blob = self.record(self.compile("tiny", "-g", "-O0"))
        blob.write_bytes(zstandard.ZstdCompressor().compress(b"x" * item["size"]))
        self.assertIn("SHA-256 mismatch", str(gate.run(self.root)))
        blob.write_bytes(blob.read_bytes()[:-1])
        self.assertIn("truncated frame", str(gate.run(self.root)))


if __name__ == "__main__":
    unittest.main()
