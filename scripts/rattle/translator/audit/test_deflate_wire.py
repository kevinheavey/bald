from collections import Counter
import unittest
import zlib

import deflate_cases
import deflate_wire as wire
import inflate_match_cases as match
import miniz_cases


class WalkTests(unittest.TestCase):
    def test_exact_end_of_all_length_and_distance_fixtures(self):
        counts = Counter()
        for back, n in miniz_cases.matches():
            src, _, data, pad = miniz_cases.pair(back, n)
            out = bytearray(len(data))
            first, last = wire.walk(src + b"extra", out, counts)
            self.assertEqual((first.kind, first.produced, first.end), (0, back, 8 * (5 + back)))
            self.assertEqual((last.kind, last.start, last.end), (1, first.end, 8 * len(src) - pad))
            self.assertEqual((last.produced, out), (len(data), data))
            self.assertEqual(last.literal, wire.FIXED)
            self.assertEqual(last.distance, wire.DIST)
        self.assertGreater(counts["overlaps"], 200)

    def test_stored_tail_can_start_in_the_same_byte(self):
        for n in range(3, 259):
            item = miniz_cases.followed(17, n, b"tail")
            data = bytearray(item.argument)
            first, second, third = wire.walk(item.data, data, Counter())
            self.assertEqual(data, item.expected)
            self.assertEqual((first.kind, second.kind, third.kind), (0, 1, 0))
            self.assertEqual(second.end, third.start)
            self.assertEqual(third.end, len(item.data) * 8)

    def test_dynamic_fixed_and_stored(self):
        counts = Counter()
        for plain in deflate_cases.inputs():
            for level in (0, 1, 9):
                data = zlib.compress(plain, level)[2:-4]
                out = bytearray(len(plain))
                blocks = wire.walk(data, out, counts)
                self.assertEqual((blocks[-1].end + 7) // 8, len(data))
                self.assertEqual(out, plain)
                for b in blocks:
                    if b.kind == 2:
                        self.assertEqual(len(b.meta), 19)
                        self.assertTrue(b.literal[256])
                        self.assertLessEqual(len(b.distance), 30)
        for i in range(3):
            self.assertGreater(counts[f"block.{i}"], 0)

    def test_exact_extra_store_threshold(self):
        seed = bytes(range(32))
        data = match.stored(seed) + match.fixed(32, 3)
        for spare in (0, 1, 31, 32, 33, 260):
            dst = bytearray(b"x" * (35 + spare))
            counts = Counter()
            self.assertEqual(wire.walk(data, dst, counts)[-1].produced, 35)
            written = seed + (seed if spare > 32 else seed[:3])
            self.assertEqual(dst, written.ljust(len(dst), b"x"))
            self.assertEqual(counts["overcopy"], int(spare > 32))

    def test_partial_and_impossible_codes(self):
        for widths in ((1, 1, 2), (2, 2, 2), (16,), (-1,)):
            with self.assertRaises(ValueError):
                wire.Alphabet(widths)
        with self.assertRaisesRegex(ValueError, "incomplete"):
            wire.Alphabet((1,), meta=True)
        with self.assertRaisesRegex(ValueError, "unassigned"):
            wire.Alphabet((1,)).symbol(wire.Bits(b"\1"))
        self.assertEqual(wire.Alphabet((1,)).symbol(wire.Bits(b"\0")), 0)
        with self.assertRaisesRegex(ValueError, "unassigned"):
            wire.Alphabet((0,)).symbol(wire.Bits(b""))

    def test_rejects_truncated_malformed_and_short_output(self):
        for data in (b"", b"\x07", b"\x01\x00\x00\x00\x00", b"\xfd\xff\xff",
                     b"\x05" + bytes(12), match.fixed(1, 3)):
            with self.assertRaises(ValueError):
                wire.walk(data, bytearray(64), Counter())
        for data in (bytes(range(251)), b"abc" * 1000):
            src = zlib.compress(data)[2:-4]
            for n in range(len(src)):
                with self.assertRaises(ValueError):
                    wire.walk(src[:n], bytearray(len(data)), Counter())
            with self.assertRaises(ValueError):
                wire.walk(src, bytearray(len(data) - 1), Counter())


if __name__ == "__main__":
    unittest.main()
