"""Sequence counts, previous state and the packed-read boundary."""
from collections import Counter
import unittest

import ruzstd_sequences_cases as cases
from ruzstd_sequences_mutations import within


class SequenceTests(unittest.TestCase):
    def test_mutate_one_loop(self):
        src = "fn a()\n{\n    same();\n}\nfn b()\n{\n    same();\n}\n"
        old, new = within(src, "b", "same();", "wrong();")
        self.assertEqual(src.replace(old, new), src[:src.rindex("same")] + "wrong();\n}\n")
        with self.assertRaises(ValueError):
            within(src, "b", "different();", "wrong();")

    def test_count(self):
        for count in (1, 127, 128, 255, 256, 32511, 32512, 98047):
            for mode in range(256):
                h = cases.Session()
                raw = cases.header(count, mode)
                self.assertEqual(h.parse(raw + b"tail"), (len(raw), ""))
                self.assertEqual((h.count, h.modes), (count, mode & 252))
        with self.assertRaises(ValueError):
            cases.header(98048, 0)

    def test_short_medium(self):
        h = cases.Session()
        h.parse(b"\x03\xac")
        self.assertEqual(h.parse(b"\x81\x23"), (0, "NotEnoughBytes { need_at_least: 3, got: 2 }"))
        self.assertEqual((h.count, h.modes), (291, 172))
        self.assertEqual(h.parse(b"\xff\x88\x12"), (0, "NotEnoughBytes { need_at_least: 4, got: 3 }"))
        self.assertEqual((h.count, h.modes), (291, 172))
        for data in (b"\0", b"\x80\0"):
            self.assertEqual(h.parse(data), (len(data), ""))
            self.assertEqual((h.count, h.modes), (0, 172))

    def test_code_ranges(self):
        for indices, start, end in [(cases.LL, 0, 131072), (cases.ML, 3, 131075)]:
            self.assertEqual(indices[0][0], start)
            self.assertEqual([a + (1 << n) for a, n in indices], [x for x, _ in indices[1:]] + [end])
        for (log, probs), n in zip(cases.DEFAULTS, (36, 29, 53), strict=True):
            self.assertEqual(len(probs), n)
            self.assertEqual(sum(map(abs, probs)), 1 << log)

    def test_both_loops(self):
        for width in (56, 57, 63):
            for rle in (True, False):
                ex = cases.boundary(width, rle)
                h, stats = cases.Session(), Counter()
                h.parse(ex.header)
                self.assertEqual(h.decode(ex.source, stats), "")
                self.assertEqual(h.sequences, [(131071, 131074, (1 << (width - 31)) - 1)])
                self.assertEqual(stats[f"triple{width}"], 1)
                self.assertEqual(stats["mixed" if rle else "all_fse"], 1)

    def test_marker_and_committed_tables(self):
        h = cases.Session()
        for width in range(8):
            h.parse(cases.header(1, 0x54))
            source = bytes([0, width, 0, 1 << width])
            self.assertEqual(h.decode(source, Counter()), "")
            self.assertEqual(h.sequences, [(0, 3, 1 << width)])
        for tail in (b"", b"\x00", b"\xff\x00"):
            self.assertEqual(h.decode(b"\x05\x00\x03" + tail, Counter()), "ExtraPadding { skipped_bits: 9 }")
            self.assertEqual(h.sequences, [(0, 3, 128)])
        h.parse(cases.header(1, 0xfc))
        self.assertEqual(h.decode(b"\x01", Counter()), "")
        self.assertEqual(h.sequences, [(5, 6, 1)])

    def test_oversized_rle_and_prefix(self):
        h = cases.Session()
        h.parse(cases.header(1, 0x54))
        for raw in (b"\x24", b"\x00\x20", b"\x00\x00\x35"):
            self.assertEqual(h.decode(raw, Counter()), "MissingByteForRleMlTable")
            self.assertEqual(h.sequences, [(777, 888, 999)])
        self.assertEqual([x.rle for x in h.tables], [0, 0, None])
        self.assertEqual(h.decode(b"\x01\x02\x03\x01", Counter()), "NotEnoughBytesForNumSequences")
        self.assertEqual(h.sequences, [(1, 6, 4)])
        self.assertEqual(h.decode(b"\x05\x00\x03\x07", Counter()), "ExtraBits { bits_remaining: 2 }")
        self.assertEqual(h.sequences, [(5, 6, 1)])


if __name__ == "__main__":
    unittest.main()
