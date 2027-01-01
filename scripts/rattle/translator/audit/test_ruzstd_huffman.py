"""Wire, table, state and source guards for Huffman decoding."""
from collections import Counter
import random
from struct import iter_unpack
import unittest

import ruzstd_huffman_cases as h
from ruzstd_huffman_source import name_borrow
from ruzstd_weights import description


class Huffman(unittest.TestCase):
    def test_packed_nibbles_and_order(self):
        for inputs in ([], [16], [-1], [0] * 129):
            with self.assertRaises(ValueError):
                h.raw(inputs)
        self.assertEqual(h.raw([1, 0, 2], 15), b"\x82\x10\x2f")
        table = h.Table()
        for fill in (0, 15):
            self.assertEqual(table.build(h.raw([1, 0, 2], fill) + b"\xff", Counter()), (3, ""))
            self.assertEqual(table.weights, [1, 0, 2])
            self.assertEqual(table.bits, [2, 0, 1, 2])
            self.assertEqual(table.ranks, [1, 1, 2])
            self.assertEqual(table.indexes, [4, 4, 2])
            self.assertEqual(table.entries, [(0, 2), (3, 2), (2, 1), (2, 1)])
        stats = Counter()
        out = table.decode(b"\x9c", 6, stats)
        self.assertEqual(out[:8], bytes(8))
        self.assertEqual(list(iter_unpack("<BBQq", out[8:])), [
            (2, 2, 2, 6), (1, 0, 0, 5), (2, 2, 3, 3), (1, 2, 3, 2),
            (1, 2, 2, 1), (1, 0, 0, 0), (2, 0, 0, -2)])
        self.assertEqual(stats["padded"], 1)

    def test_canonical_histograms(self):
        rng = random.Random(42)
        for width in range(1, 12):
            for wire in (h.raw(range(1, width + 1)), h.tree(rng, width)):
                t = h.Table()
                self.assertEqual(t.build(wire, Counter()), (len(wire), ""))
                self.assertEqual(t.width, width)
                self.assertEqual(len(t.entries), 1 << width)
                self.assertEqual(t.entries, sorted(t.entries, key=lambda p: (-p[1], p[0])))
                histogram = Counter(t.entries)
                self.assertEqual(histogram, Counter({
                    (i, bits): 1 << (width - bits) for i, bits in enumerate(t.bits) if bits
                }))
                self.assertEqual(t.indexes[0], 1 << width)
                for i in range(1, width + 1):
                    self.assertEqual(t.indexes[i], sum(n for (_, b), n in histogram.items() if b >= i))

    def test_failed_reuse(self):
        t = h.Table()
        t.build(h.raw([1, 2, 3]), Counter())
        ranks, indexes = t.ranks[:], t.indexes[:]
        self.assertEqual(t.build(b"\x84\x34", Counter()),
                         (0, "NotEnoughBytesInSource { got: 1, need: 3 }"))
        self.assertEqual(t.weights, [1, 2, 3, 0, 0])
        self.assertEqual(t.bits, [3, 2, 1, 3])
        for ws, error in (([13, 15], "WeightBiggerThanMaxNumBits { got: 13 }"),
                          ([0, 0], "MissingWeights"), ([3, 1], "LeftoverIsNotAPowerOf2 { got: 3 }")):
            self.assertEqual(t.build(h.raw(ws), Counter()), (0, error))
            self.assertEqual((t.entries, t.width, t.bits), ([], 3, [0, 0, 0]))
        self.assertEqual(t.build(h.raw([11, 11]), Counter()), (0, "MaxBitsTooHigh { got: 12 }"))
        self.assertEqual((t.entries, t.width, t.bits), ([], 12, [2, 2, 1]))
        self.assertEqual((t.ranks, t.indexes), (ranks, indexes))

    def test_interleaved_exits(self):
        t = h.Table()
        stats = Counter()
        for n in (255, 256, 257):
            wire = description(n)
            self.assertEqual(t.build(wire + b"\xff", stats), (len(wire), ""))
            self.assertEqual(t.weights, ([0] if n == 257 else []) + [1] * min(n, 256))
            self.assertEqual(t.entries[-1][0], n % 256)
        self.assertEqual((stats["exit0"], stats["exit1"]), (1, 2))
        old = t.weights[:]
        for data in (b"", b"\x00", b"\xff\x00"):
            self.assertEqual(t.build(h.compressed(5, [16, 16], data), stats),
                             (0, "ExtraPadding { skipped_bits: 9 }"))
            self.assertEqual(t.weights, old)
        for wire in (description(258), h.compressed(5, [32], b"\x00\x80")):
            self.assertEqual(t.build(wire, stats), (0, "TooManyWeights { got: 256 }"))
            self.assertEqual(len(t.weights), 256)

    def test_named_borrow_scope(self):
        part = "                self.weights.clear();\n" + "self.weights.push(w);\n" * 6
        end = "            // If the header byte is greater\nself.weights"
        named = name_borrow(part + end)
        self.assertTrue(named.startswith("                let weights_out = &mut self.weights;\n"))
        self.assertEqual(named.count("weights_out."), 7)
        self.assertTrue(named.endswith(end))
        self.assertEqual(name_borrow(part + end, peer=True), "\n" + part + end)
        for broken in ("weights_out" + part + end, part + "self.weights" + end, part):
            with self.assertRaises(ValueError):
                name_borrow(broken)


if __name__ == "__main__":
    unittest.main()
