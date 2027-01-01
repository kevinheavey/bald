"""Pure checks on the cursor oracle, method contracts and frame trace selection."""
from collections import Counter
import struct
import unittest
from unittest.mock import patch

import ruzstd_bits_cases as samples
import ruzstd_bits_frames as frames
import ruzstd_bits_source as source


class Reverse(unittest.TestCase):
    def test_high_end_and_padding(self):
        state = samples.Window(b"\x01\x9f", Counter())
        self.assertEqual(state.operation(1, 4), (9, 0, 0))
        peek = state.operation(5, 1, 7, 4)
        self.assertEqual(peek, (1, 112, 1))
        self.assertEqual(struct.unpack("<QQQqQBQQ", state.encode(peek)),
                         (*peek, 12, 0, 4, 48, 0x9f01 << 48))
        self.assertEqual(state.operation(2, 1, 7, 4), peek)
        zeros = state.operation(2, 56, 56, 56)
        self.assertEqual(zeros, (0, 0, 0))
        self.assertEqual(struct.unpack("<QQQqQBQQ", state.encode(zeros)),
                         (*zeros, -168, 0, 56, 176, 0))
        self.assertEqual((state.counts["packed"], state.counts["split"]), (1, 1))

    def test_overlap_and_peeks(self):
        state = samples.Window(bytes(range(10)), Counter())
        self.assertEqual(state.operation(1, 13), (0x908 >> 3, 0, 0))
        state.refill()
        self.assertEqual((state.at, state.window), (13, 8))
        for item in ((5, 1, 3, 53), (1, 57), (2, 31, 57, 0), (4, 60)):
            with self.assertRaises(ValueError):
                state.operation(*item)
        state.advance(59)
        state.refill()
        self.assertEqual((state.at, state.window), (72, 72))
        self.assertEqual(state.operation(3, 56), (0, 0, 0))
        for widths in (b"\x01", b"\x00\x00\x39"):
            with self.assertRaises(ValueError):
                samples.data([(b"", widths, [])])

    def test_trace_cases(self):
        _, _, counts = samples.data(samples.small())
        self.assertEqual(counts["response"], "e5eb6a9a3d6aa0607ad8600523f072c8b5083ec775abd71aa1b633aa67cd74c8")
        self.assertEqual(counts["refill"], 70)
        self.assertTrue(all(counts[x] for x in ("keep", "word", "last", "short", "padding", "zero")))

    def test_contracts_leave_all_statements_and_tests(self):
        names = ("new", "peek_bits", "peek_bits_triple", "consume", "refill",
                 "get_bits", "get_bits_triple", "bits_remaining")
        methods = "".join(f"    pub fn {name}() {{\n        test_{name}();\n    }}\n" for name in names)
        tests = "#[cfg(test)]\nmod test {}\n"
        raw = methods + tests
        checked = source.annotate(raw)
        self.assertEqual(checked.count("total_if {"), 7)
        self.assertEqual(checked.count("panics_only_if {"), 7)
        self.assertEqual(checked.count("#[total]"), 1)
        self.assertTrue(checked.endswith(tests))
        for name in names:
            self.assertEqual(checked.count(f"test_{name}();"), 1)
        with self.assertRaises(ValueError):
            source.annotate(methods + raw)

    def test_inlined_comparison_and_destinations_must_be_unique(self):
        body = f"100 <{frames.RUNS}>:\n 111: cmp $0x38,%cl\n 114: jbe 120 <target>\n 118: mov %cl,%al"
        with patch.object(frames, "listing", return_value=body):
            self.assertEqual(frames.split(None), ("cl", dict(width=17, packed=32, split=24)))
        for bad in (body.replace("0x38", "0x39"), body.replace("jbe", "ja"),
                    body.replace("120", "118"), body + "\n" + body.split("\n", 1)[1]):
            with patch.object(frames, "listing", return_value=bad), self.assertRaises(ValueError):
                frames.split(None)
