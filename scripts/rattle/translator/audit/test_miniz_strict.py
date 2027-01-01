"""Negative and boundary checks for the miniz client and collector model."""
from struct import pack
import unittest
import zlib

import compression
import miniz_cases as samples
import miniz_source as source
import miniz_trace


class Miniz(unittest.TestCase):
    def test_checked_piece(self):
        code = compression.client()
        declaration = "fn deflate_piece("
        piece = declaration + code.decode().split(declaration)[1]
        self.assertEqual(source.reference(code).decode().count(piece), 1)
        driver, lib = source.combined(code, True)
        self.assertNotIn(declaration, driver)
        self.assertEqual(lib.count(source.shards.KERNEL + "(1, out)"), 1)
        self.assertNotIn("zlib_rs::", lib)
        self.assertIn("dec.block_boundary_state()?.num_bits == 0", lib)
        with self.assertRaises(ValueError):
            source.combined(code + piece.encode(), True)

    def test_codes(self):
        widths = set()
        for d, n in samples.matches():
            last, more, plain, trailing = samples.pair(d, n)
            self.assertEqual(len(plain), d + n)
            self.assertEqual(plain[d:], plain[:-d])
            self.assertEqual(zlib.decompress(last, -15), plain)
            self.assertEqual(more[-1] >> (8 - trailing), (1 << trailing) - 1)
            widths.add(trailing)
        self.assertEqual(widths, set(range(8)))
        self.assertEqual(len(list(samples.path_cases())), 112)

    def test_saved_state(self):
        data = b"abc"
        block = samples.stored(data)
        c = samples.Trace(samples.Case(3, 3, block, data), 0)
        log = pack("<bIIBBIII", samples.BOUNDARY, len(block), 3, 0, 0, 0, 0, 1)
        buffer = b"\xa7abc\xa7"

        def answer(steps, output):
            return pack("<BI", 0, len(steps)) + steps + output

        record = answer(log, buffer)
        tail = answer(data, pack("<I", zlib.adler32(data)))
        good = record * 2 + tail
        self.assertEqual(samples.validate([c], good)["accepted"], 1)
        for index in (0, 1, 5, 9, 10, 11, 15, 19):
            changed = log[:index] + bytes([log[index] ^ 1]) + log[index + 1:]
            with self.assertRaises(ValueError):
                samples.validate([c], answer(changed, buffer) * 2 + tail)
        for bad in (good + b"!", good[:-1], record + answer(log, b"\xa7abd\xa7") + tail,
                    answer(log, buffer[:-1] + b"x") * 2 + tail, record * 2 + answer(data, bytes(4))):
            with self.assertRaises(ValueError):
                samples.validate([c], bad)

    def test_wrapped_checksum(self):
        data = b"abc"
        trailer = pack(">I", zlib.adler32(data))
        stream = b"\x78\x01" + samples.stored(data) + b"\x03\x00" + trailer
        c = samples.Trace(samples.Case(1, 3, stream, data))
        log = pack("<bIIBBIIIbII", 3, 10, 3, 0, 0, 120, 1, zlib.adler32(data), 0, 6, 0)
        self.assertEqual(zlib.decompress(stream), data)
        record = pack("<BI", 0, len(log)) + log + b"\xa7abc\xa7"
        self.assertEqual(samples.validate([c], record * 2)["resumes"], 1)
        with self.assertRaises(ValueError):
            samples.validate([c], record.replace(pack("<I", zlib.adler32(data)), bytes(4)) * 2)

    def test_decisions(self):
        items = list(samples.joined())[:2]
        yes, no = pack("<BI", 0, 0), pack("<BI", 1, 0)
        self.assertEqual(samples.decisions(items, yes + no), {"accepted": 1, "rejected": 1})
        for bad in (yes + no + b"x", no + yes, yes * 2, no * 2):
            with self.assertRaises(ValueError):
                samples.decisions(items, bad)

    def test_copy_trace(self):
        with self.assertRaises(ValueError):
            miniz_trace.check_paths(["piece", "match 1 3", "checksum 1 4"])


if __name__ == "__main__":
    unittest.main()
