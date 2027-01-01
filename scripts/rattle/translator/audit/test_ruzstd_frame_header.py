"""Wire-level Zstd frame header boundary cases and byte consumption."""
from collections import Counter
import unittest

from ruzstd_frame_header_cases import FIRST_SKIP, MAGIC, ROW, data, expected, packets, widths


class Headers(unittest.TestCase):
    def test_descriptor_and_dictionary(self):
        # Reserved and unused flags are inspected without rejecting
        # the header. A dictionary ID of zero means no dictionary.
        packet = MAGIC + b"\x7f\0\0\0\0\x82\x01" + b"tail"
        self.assertEqual(expected(packet),
                         [0, 11, 11, 127, 0, 0, 0, 642, 0, 642, 1, 1, 1, 1, 3, 2, 4, 0])
        self.assertEqual(expected(MAGIC + b"\x23\x11\x22\x33\x44\x01")[5:10],
                         [1, 0x44332211, 1, 0, 1])

    def test_field_boundaries(self):
        packet = MAGIC + b"\xc3" + bytes(13)
        self.assertEqual(widths(packet[4]), (1, 4, 8))
        for n in range(len(packet)):
            tag = 3 if n < 4 else 4 if n == 4 else 5 if n == 5 else 6 if n < 10 else 7
            row = expected(packet[:n])
            self.assertEqual(row[:3], [tag, n, 0])
            self.assertEqual(row[-1], 1)
        self.assertEqual(expected(packet + MAGIC)[:3], [0, 18, 18])

    def test_window_limit_is_exclusive(self):
        for w, value, bad in ((0, 1024, 0), (1, 1152, 0), (254, 14 << 38, 0), (255, 15 << 38, 1)):
            self.assertEqual(expected(MAGIC + bytes((0, w)))[8:10], [bad, value])
        # In a single segment the size itself supplies the window.
        self.assertEqual(expected(MAGIC + b"\xe0" + b"\xff" * 8)[7:10],
                         [(1 << 64) - 1, 0, (1 << 64) - 1])

    def test_skipped_frame_header_stops_before_payload(self):
        for k in (-1, 0, 15, 16):
            magic = FIRST_SKIP + k
            header = magic.to_bytes(4, "little") + b"\x08\0\0\0"
            if k in (0, 15):
                self.assertEqual(expected(header[:7])[:2], [4, 7])
                self.assertEqual(expected(header + MAGIC)[:5], [2, 8, 0, magic, 8])
            else:
                self.assertEqual(expected(header + MAGIC)[:4], [1, 4, 0, magic])

    def test_corpus(self):
        samples = list(dict.fromkeys(packets()))
        request, answer, counts = data(samples)
        self.assertEqual(len(request), sum(len(p) + 1 for p in samples))
        self.assertEqual(len(answer), ROW.size * len(samples))
        self.assertEqual(counts, Counter(ok=1537, bad_magic=43, skip=128, magic=58, descriptor=209,
                                         window=128, dictionary=449, content_size=929, window_too_big=130))
        self.assertEqual({p[4] for p in samples if p.startswith(MAGIC) and len(p) > 4}, set(range(256)))


if __name__ == "__main__":
    unittest.main()
