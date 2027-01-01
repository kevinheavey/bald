"""Negative controls for the compression oracle and the captured decoder."""
from struct import pack
import unittest
import zlib

import zlib_stream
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

    def test_decoder_includes_the_real_checksum_call(self):
        code = client()
        self.assertEqual(code.count(b"fn deflate_piece("), 1)
        self.assertIn(b"dec.block_boundary_state()?.num_bits == 0", code)
        self.assertIn(b"written == out.len()", code)
        self.assertIn(b"then(|| zlib_rs::adler32::adler32(1, out))", code)

    def test_checksum_cannot_be_omitted_or_replaced_with_the_length(self):
        data = b"abc"
        for op in (2, 3):
            case = Case(op, len(data), b"", data)
            answer = frame(data) + pack("<I", zlib.adler32(data))
            self.assertEqual(validate([case], answer), [len(answer)])
            for wrong in (b"", pack("<I", len(data)), pack("<I", zlib.adler32(data) ^ 1)):
                with self.assertRaisesRegex(ValueError, "piece checksum"):
                    validate([case], frame(data) + wrong)

    def test_inflate_member_end_is_distinct_from_consuming_the_input(self):
        plain = b"abc"
        first = zlib.compress(plain)
        wire = first + first
        case = zlib_stream.Sample(1, wire, cap=3, plain=plain, used=len(first))

        def record(used, written=3, code=2):
            return pack("<BIQQB", code, 0, used, written, 0) + plain

        right = record(len(first))
        self.assertEqual(zlib_stream.validate([case], right)[1], [len(right)])
        for wrong in (record(len(wire)), record(len(first), 2), record(len(first), code=0),
                      right[:-1], right + b"x"):
            with self.assertRaises(ValueError):
                zlib_stream.validate([case], wrong)

    def test_split_input_limits_count_and_dictionary(self):
        samples = [zlib_stream.Sample(4, b"abcdef", seed=0, split=1, cap=1, plain=b"b", used=5)]
        last = pack("<BIQQB", 2, 0, 5, 1, 0) + b"b"
        first = pack("<BIQQB", 0, 0, 1, 0, 0)
        zlib_stream.validate(samples, first + last)
        for changed in [(2, 0), (0, 1)]:
            with self.assertRaisesRegex(ValueError, "bad first step"):
                zlib_stream.validate(samples, pack("<BIQQB", 0, 0, *changed, 0) + last)
        dictionary = zlib_stream.Sample(1, b"abc", dictionary=4242)
        zlib_stream.validate([dictionary], pack("<BIQQB", 3, 4242, 3, 0, 0))
        with self.assertRaisesRegex(ValueError, "dictionary ID"):
            zlib_stream.validate([dictionary], pack("<BIQQB", 3, 42, 3, 0, 0))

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
