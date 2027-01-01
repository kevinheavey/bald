"""Boundary cases where combining arbitrary words differs from joining valid streams."""
import unittest
import zlib

import adler_combine as combine
import codec_proof


class AdlerCombination(unittest.TestCase):
    def test_canonical(self):
        data = bytes(range(256)) * 2049
        want = zlib.adler32(data)
        for i in [0, 1, combine.BASE, 256 << 10, len(data) - 1, len(data)]:
            a, b = zlib.adler32(data[:i]), zlib.adler32(data[i:])
            self.assertEqual(combine.combined(a, b, len(data) - i), want)

    def test_overlap(self):
        # With two 0xffff halves the low component after two reductions
        # is 0x1000c. Packing forces bit 16 even for an even high sum.
        for high in range(4):
            word = 0xffff + (high << 16)
            self.assertEqual(combine.combined(word, 0xffff, 0), ((high | 1) << 16) + 12)
        # Conversely, the top bit of a high sum of 65547 is truncated.
        self.assertEqual(combine.combined(0xfffffff0, 0xffff0000, 1), 0x000bffef)
        self.assertEqual(combine.combined(0xffffffff, 0xffffffff, (1 << 64) - 1), 0x0b73000c)

    def test_same_contract(self):
        from_bald = codec_proof.CONTRACTS["adler32_combine"]
        self.assertIn("ensures exact", from_bald)
        self.assertIn("ensures canonical", from_bald)
        self.assertEqual(from_bald.replace("second_len", "len2").replace("first", "adler1")
                         .replace("second", "adler2"), combine.contract().strip("\n"))


if __name__ == "__main__":
    unittest.main()
