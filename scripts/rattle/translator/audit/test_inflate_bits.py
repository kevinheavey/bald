"""Check independent witnesses for common decoder lookahead and short-input mistakes."""
from collections import Counter
from struct import pack, unpack
import unittest

import inflate_bits_cases as c


class Reader(unittest.TestCase):
    def test_recover_unread_bytes_and_leave_suffix_intact(self):
        # Only 15 real bytes are available. Two 4-bit requests can never
        # both start under the >=15 condition, even though both fit.
        values, done, read, b, h = c.codes(b"\xab" + bytes(14), 0, 0, bytes([4, 4]))
        self.assertEqual((values, done, read, b, h), (pack("<Q", 11) + b"\xcd" * 8, 1, 1, 4, 10))
        values, done, read, b, h = c.codes(b"\xab" + bytes(15), 0, 0, bytes([4, 4]))
        self.assertEqual((values, done, read, b, h), (pack("<QQ", 11, 10), 2, 1, 0, 0))

    def test_sub_byte_start(self):
        values, done, read, b, h = c.codes(b"\xa6" + bytes(14), 3, 7, bytes([0, 3, 3]))
        self.assertEqual((values, done, read, b, h), (pack("<QQQ", 0, 7, 6), 3, 1, 5, 20))

    def test_need_bits_across_caller_buffers(self):
        stats = Counter()
        raw = c.run(b"\xfc\x81", 0, 1, b"",
                    [(c.NEED, 9, 0), (c.UPDATE, 1, 1), (c.NEED, 9, 0), (c.BITS, 9, 0)], stats)
        self.assertEqual(stats["need_input"], 1)
        self.assertEqual(unpack("<BQBQIII", raw[:30]), (1, 0, 8, 252, 1, 0, 1))
        self.assertEqual(unpack("<BQBQIII", raw[30:60]), (0, 0, 8, 252, 0, 1, 2))
        self.assertEqual(unpack("<BQBQIII", raw[-30:]), (0, 508, 16, 0x81fc, 1, 0, 2))

    def test_64_bit_word_and_truncated_high_bits(self):
        raw = c.run(b"\xff", 0, 1, b"", [(c.PRIME, 63, 3), (c.NEED, 64, 0)], Counter())
        self.assertEqual(unpack("<BQBQIII", raw[-30:]), (0, 0, 71, 2**63 + 3, 1, 0, 8))

    def test_sync_excludes_speculative_bits(self):
        steps = [(c.REFILL, 0, 0), (c.DROP, 32, 0), (c.SYNC, 0, 0)]
        raw = c.run(bytes(range(8)), 0, 8, b"", steps, Counter())
        self.assertEqual(raw[-34:-30], bytes([4, 5, 6, 0]))
        self.assertEqual(unpack("<BQBQIII", raw[-30:]), (0, 3, 0, 7, 7, 1, 1))

    def test_extremes_and_alignment_coverage(self):
        _, _, info = c.data(c.samples())
        self.assertEqual((info["cases"], info["word_alignments"]), (28359, 8))
        self.assertEqual((info["fast_cases"], info["slow_cases"]), (3648, 3648))
        self.assertEqual((info["short_loops"], info["need_input"]), (584, 5691))
        self.assertEqual(info["speculative_sync_cases"], 8 * 40)


if __name__ == "__main__":
    unittest.main()
