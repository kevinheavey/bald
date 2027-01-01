"""Reject changed frame decisions, mutation order and incomplete DWARF evidence."""
from dataclasses import replace
from struct import pack
import unittest
import zlib

import dwarf
import dwarf_cases as cases
import dwarf_release as release
import dwarf_source as source


class ValidatorChecks(unittest.TestCase):
    def test_wire_and_reply(self):
        raw = b"tail\0"
        sample = cases.decode("valid", 1, zlib.compress(raw), len(raw), raw)
        answer = cases.block(pack("<BQI", 0, 1, len(raw)) + raw)
        dwarf.validate([sample], answer)
        for reply in (answer[:-1], answer + b"x", answer[:2], answer[:-1] + b"z",
                      answer[:5] + bytes(8) + answer[13:], pack("<I", 42) + answer[4:]):
            with self.assertRaises(ValueError):
                dwarf.validate([sample], reply)
        neg = cases.decode("fault", 2, b"", 9)
        neg.validate(pack("<BQI", 0, 0, 9) + b"x" * 9)
        for value in ((0, 0, 10), (0, 1, 9), (1, 0, 9)):
            with self.assertRaises(ValueError):
                neg.validate(pack("<BQI", *value) + b"x" * 9)
        with self.assertRaises(ValueError):
            cases.decode("wrong", 1, b"", 3, raw)

    def test_two_phase_error_geometry(self):
        source = cases.Section(b".debug_info", b"abcd" * 16, align=16)
        wrapped = cases.wrap(source, 1)
        fault = replace(wrapped, data=b"?")
        pending = replace(wrapped, size=len(source.data), align=source.align)
        result = "truncated compression header"
        case = cases.expansion("late", 1, [wrapped, fault], 128, result, [pending, fault], [source.data])
        prefix = b"\x01" + cases.block(result.encode())
        tail = pack("<I", 1) + cases.block(source.data)
        case.validate(prefix + pending.after() + fault.after() + tail)
        for changed in (wrapped, source, replace(pending, flags=0), replace(pending, data=source.data)):
            with self.assertRaises(ValueError):
                case.validate(prefix + changed.after() + fault.after() + tail)
        with self.assertRaises(ValueError):
            case.validate(prefix + pending.after() + fault.after() + pack("<I", 0))

    def test_exact_source(self):
        original, focused = source.build()
        raw = source.sources()
        self.assertIn(raw["compression/codec"], original)
        for key in ("compression/codec", "compression/replaced"):
            self.assertIn(raw[key], focused)
        self.assertIn(raw["compression/lib"].split("mod replaced;")[1], focused)
        self.assertIn("get_calculated_checksum()", focused)
        self.assertIn(".zip(storage)", focused)
        self.assertIn("pending.resolve(objects, &sections)", focused)
        self.assertIn("inventory_with", original)
        self.assertIn("bald_validate_compression::{codec as published, prepare}", original)
        with self.assertRaises(ValueError):
            source.region(focused + focused, "pub fn compression(", "fn main()")

    def test_coverage_and_refusals(self):
        for key, (_, features, _) in release.CODECS.items():
            if key == "miniz_oxide":
                self.assertNotIn("block-boundary", features)
            if key == "adler2":
                self.assertEqual(features, [])
        bogus = "ERROR: Checking the theorem of //changed failed: (Exit 1): executing RattleTheorem command\n"
        bogus += "error: nothing named `FrameDecoder` is in scope\nfound 1 error\n"
        labels = {k: "//pkg/" + k for k in [*release.CODECS, "rt_buf", "rt_cpu"]}
        with self.assertRaises(ValueError):
            release.proof(bogus, labels)
        with self.assertRaises(RuntimeError):
            release.proof("ERROR: linker terminated abnormally", labels)


if __name__ == "__main__":
    unittest.main()
