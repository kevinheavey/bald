"""Independent observations of window storage and the interrupted matcher."""
from collections import Counter
from struct import pack, unpack_from
import unittest
import zlib

import inflate_match_cases as matches
import inflate_resume_cases as resume
import inflate_window_cases as cases
import inflate_window_source as source


class History(unittest.TestCase):
    def test_cursor_and_spare(self):
        padding = bytes(range(64))
        steps = [(cases.ADLER, 0, b"xy"), (cases.RAW, 1, b"Z"), (cases.CLEAR, 0, b""),
                 (cases.RAW, 31, b"c"), (cases.ADLER, 31, b"longer")]
        _, reply = cases.record(4, 4, 3, 1, b"abcd" + padding, steps, Counter())
        seen = zlib.adler32(b"xy")
        expected = [(4, 1, b"ybcx"), (4, 2, b"yZcx"), (0, 0, b"yZcx"), (1, 1, b"cZcx"), (4, 0, b"nger")]
        self.assertEqual(len(reply), 80 * len(expected))
        for i, (have, head, area) in enumerate(expected):
            seed = zlib.adler32(b"xylonger") if i == 4 else seen
            self.assertEqual(reply[80 * i:80 * i + 80], pack("<3I", seed, have, head) + area + padding)

    def test_checksum_boundaries(self):
        area = b"." * 64
        seed = 0xffffffff
        steps = [(cases.ADLER, 6, b""), (cases.CRC, 5, b"ABC"), (cases.ADLER, 31, b"ABC"),
                 (cases.CLEAR, 1, b""), (cases.CRC, 7, b"def")]
        _, reply = cases.record(0, 0, 0, seed, area, steps, Counter())
        old = pack("<3I", seed, 0, 0) + area
        new = pack("<3I", zlib.adler32(b"ABC", seed), 0, 0) + area
        self.assertEqual(reply, old + pack("<I", zlib.crc32(b"ABC")) + old + new * 2
                         + pack("<I", zlib.crc32(b"ABCdef")) + new)
        for have, head, n in [(4, 4, 68), (3, 4, 68), (3, 2, 68), (4, 0, 67), (5, 0, 68)]:
            with self.assertRaises(ValueError):
                cases.record(4, have, head, seed, bytes(n), steps, Counter())

    def test_history_lost_only_on_resume(self):
        for d in (512, 513):
            sample = matches.Case(9, bytes(range(256)) * 2, b"!", d, 5, 2)
            request, response = resume.indexed(sample)
            self.assertEqual(request[4:], sample.indexed())
            prefix = sample.expected(260) + sample.expected(2)
            self.assertEqual(response[:len(prefix)], prefix)
            if d == 512:
                extra = pack("<BII", 0, 0, 3) + bytes([3, 4, 5])
                expected = b"!" + bytes(range(1, 6))
            else:
                extra = pack("<BII", 2, 0, 0)
                expected = b"!\x00\x01"
            self.assertEqual(response[len(prefix):-4], extra)
            self.assertEqual(unpack_from("<I", response, len(response) - 4)[0], zlib.adler32(sample.history + expected))
        for invalid in [matches.Case(9, b"", b"!", 2, 5, 2), matches.Case(9, b"", b"!", 1, 5, 5)]:
            with self.assertRaises(ValueError):
                resume.indexed(invalid)

    def test_coverage(self):
        items = list(resume.samples())
        self.assertEqual({c.length for c in items}, set(range(3, 259)))
        self.assertEqual({c.length - c.room for c in items}, set(range(1, 259)))
        self.assertEqual({c.bits for c in items}, set(range(9, 16)))
        self.assertEqual({c.distance for c in items if c.distance >= 32768}, {32768})
        self.assertTrue(any(c.distance > c.size and c.corrupt for c in items))
        _, _, _, counts = resume.data(items)
        self.assertEqual((counts["cases"], counts["lost_history"], counts["resumed"]), (992, 301, 691))

    def test_projection(self):
        code = source.fixture()
        self.assertIn("assert!(op <= 1);", code)
        self.assertNotIn("Crc32Fold", code)
        self.assertIn("Crc32Fold::new()", source.additions()[source.WINDOW])
        self.assertIn("interrupted(", source.client())
        self.assertNotIn("paired(", source.client())
        with self.assertRaises(ValueError):
            source.adler_body("    pub(crate) fn extend(\n    #[cfg(test)]\n    pub fn new_in")


if __name__ == "__main__":
    unittest.main()
