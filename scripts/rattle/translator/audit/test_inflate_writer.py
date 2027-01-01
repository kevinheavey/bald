"""Check spare bytes, exact thresholds and overlap semantics independently of the compiler."""
from collections import Counter
import unittest

import inflate_writer_cases as c


class Writer(unittest.TestCase):
    def test_last_vector_equality_distinguishes_window(self):
        for w in (8, 16, 32):
            for delta in (-1, 0, 1):
                dst = w + 1
                initial = bytes(range(dst + 3 + w + delta))
                history = bytes(range(64, 192))
                for op in (c.MATCH, c.WINDOW):
                    data = bytearray(initial)
                    end = c.apply(data, dst, history, op, w, w, 3, Counter())
                    self.assertEqual(end, dst + 3)
                    self.assertEqual(data[:dst], initial[:dst])
                    count = w if (delta >= 0 if op == c.WINDOW else delta > 0) else 3
                    source = initial[1:] if op == c.MATCH else history[w:]
                    self.assertEqual(data[dst:dst + count], source[:count])
                    self.assertEqual(data[dst + count:], initial[dst + count:])

    def test_original_spare_bytes_vs_already_written_bytes(self):
        data = bytearray(range(32))
        c.apply(data, 8, b"", c.MATCH, 8, 3, 2, Counter())
        self.assertEqual(data[8:16], bytes(range(5, 13)))
        data = bytearray(range(64))
        c.apply(data, 16, b"", c.MATCH, 8, 9, 9, Counter())
        self.assertEqual(data[16:32], bytes(range(7, 16)) + bytes(range(7, 14)))

    def test_model_matches_naive_chunk_at_a_time(self):
        for w in (8, 16, 32):
            for distance in range(1, 2 * w + 2):
                for n in {0, 1, w, distance - 1, distance, distance + 1, 258}:
                    pos = distance + 16
                    expected = bytearray(i % 256 for i in range(pos + n + w + 1))
                    got = expected.copy()
                    if n > distance:
                        for i in range(pos, pos + n):
                            expected[i] = expected[i - distance]
                    else:
                        for i in range(pos, pos + n, w):
                            expected[i:i + w] = expected[i - distance:i - distance + w]
                    self.assertEqual(c.apply(got, pos, b"", c.MATCH, w, distance, n, Counter()), pos + n)
                    self.assertEqual(got, expected)

    def test_invalid_span_is_not_a_sample(self):
        for op, arg, n in [(c.MATCH, 0, 1), (c.MATCH, 3, 1), (c.MATCH, 1, 3),
                           (c.WINDOW, 2, 1), (c.PUSH, 0, 0)]:
            with self.assertRaises(ValueError):
                c.apply(bytearray(4), 2, bytes(66), op, 32, arg, n, Counter())

    def test_full_shards_and_spare_coverage(self):
        _, _, stats = c.data(c.samples())
        self.assertEqual((stats["cases"], stats["steps"]), (15757, 36585))
        self.assertEqual(stats["shard_cases"], len(c.WIDTHS))
        self.assertEqual((stats["reads_spare"], stats["reads_previous_chunk"]), (501, 1256))
        self.assertEqual((stats["overcopy"], stats["reads_padding"]), (8934, 556))


if __name__ == "__main__":
    unittest.main()
