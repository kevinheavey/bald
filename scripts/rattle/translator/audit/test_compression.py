"""Negative controls for the compression oracle and the captured decoder."""
from struct import pack
import unittest
import zlib

from compression import client
from deflate_cases import Case, exact, match_three, validate


def frame(payload=b"", status=0):
    return pack("<BI", status, len(payload)) + payload


class CompressionChecks(unittest.TestCase):
    def test_handmade_blocks_force_overlapping_matches(self):
        for distance, expected in enumerate((b"AAAA", b"ABABA", b"ABCABC", b"ABCDABC"), 1):
            block, plain = match_three(distance)
            self.assertEqual(plain, expected)
            self.assertEqual(zlib.decompress(block, -15), expected)
        for distance in [0, 5]:
            with self.assertRaises(ValueError):
                match_three(distance)

    def test_decoder_stops_at_the_separate_checksum_call(self):
        code = client()
        self.assertEqual(code.count(b"fn deflate_piece("), 1)
        self.assertIn(b"dec.block_boundary_state()?.num_bits == 0", code)
        self.assertIn(b"written == out.len()", code)
        self.assertNotIn(b"zlib_rs::", code)

    def test_compressed_bytes_require_one_complete_stream(self):
        plain = b"compressed data" * 512
        encoded = zlib.compress(plain)
        sample = Case(5, 6, plain, plain)
        self.assertEqual(validate([sample], frame(encoded)), [5 + len(encoded)])
        for changed in [encoded[:-1], encoded + b"x", encoded + encoded, zlib.compress(b"short")]:
            with self.assertRaises(ValueError):
                validate([sample], frame(changed))
        with self.assertRaises(zlib.error):
            exact(encoded, -15)

    def test_length_status_and_partial_bytes(self):
        limited = Case(1, 2, b"bad", None)
        block = Case(2, 3, b"bad", None)
        self.assertEqual(validate([limited, block], frame(b"xy", 1) + frame(b"abc", 1)), [7, 15])
        for sample, observed in [(limited, frame()), (limited, frame(b"abc", 1)),
                                 (limited, frame(b"ab", 1)[:-1]), (block, frame(b"xy", 1)),
                                 (block, frame(b"xyz", 1) + b"x")]:
            with self.assertRaises(ValueError):
                validate([sample], observed)


if __name__ == "__main__":
    unittest.main()
