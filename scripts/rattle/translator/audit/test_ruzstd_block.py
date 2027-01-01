"""Block-sized observations exposing state carried across reads and errors."""
from collections import Counter
import unittest

import ruzstd_block_cases as cases


class BlockTests(unittest.TestCase):
    def trial(self, name):
        case = next(t for t in cases.examples() if t.name == name)
        return cases.Decoder(case, Counter()), case.chunks

    def test_repeat_and_clear(self):
        reader, blocks = self.trial("replicate")
        for src, size, output, offsets, occupied in zip(
                blocks, [8, 5, 2], [b"ZZZZ", b"ZZZZQQQQ", b"ZZZZQQQQ"],
                [(1, 1, 4), (1, 1, 1), (1, 1, 1)], [1, 1, 0], strict=True):
            self.assertEqual(reader.read(src + b"tail")[1:], (size, b"tail", ""))
            self.assertEqual(reader.ring.live, output)
            self.assertEqual(reader.ring.offsets, offsets)
            self.assertEqual(len(reader.fse.sequences), occupied)
            self.assertEqual(reader.state, 0)

    def test_extra_bits_retain_sequences(self):
        for name, expected, error in [
                ("extra_after_zero", 1, "DecompressBlockError(DecodeSequenceError(ExtraBits { bits_remaining: 8 }))"),
                ("long_empty", 0, "")]:
            reader, (seed, empty, reuse) = self.trial(name)
            self.assertFalse(reader.read(seed)[3])
            self.assertEqual(reader.read(empty)[3], error)
            self.assertEqual(reader.ring.live, b"ZZZZ")
            self.assertEqual(len(reader.fse.sequences), expected)
            self.assertEqual(reader.state, int(bool(error)))
            self.assertFalse(reader.read(reuse)[3])
            self.assertEqual(reader.ring.live, b"ZZZZQQQQ")

    def test_failed_execution_leaves_prefix_and_history(self):
        reader, (body,) = self.trial("cut_literals")
        self.assertEqual(reader.read(body)[1:], (0, b"",
            "DecompressBlockError(ExecuteSequencesError(NotEnoughBytesForSequence { wanted: 2, have: 1 }))"))
        self.assertEqual(reader.ring.live, b"xxxx")
        self.assertEqual(len(reader.fse.sequences), 2)
        reader, (body,) = self.trial("zero")
        self.assertEqual(reader.read(body)[3], "DecompressBlockError(ExecuteSequencesError(ZeroOffset))")
        self.assertEqual(reader.ring.offsets, (0, 1, 4))
        self.assertEqual(reader.ring.live, b"")

    def test_invalid_header_retains_bytes(self):
        reader, _ = self.trial("replicate")
        reserved = cases.header(3, cases.LIMIT + 1)
        self.assertEqual(reader.read(reserved + b"suffix")[1:], (0, b"suffix", "FoundReservedBlock"))
        self.assertEqual(reader.header, reserved)
        self.assertIn("BlockSizeTooLarge", reader.read(cases.header(2, cases.LIMIT + 1))[3])
        self.assertEqual(reader.read(cases.header(1, 0) + b"+end")[1:], (1, b"end", ""))
        self.assertEqual(reader.header, bytes(3))

    def test_short_raw_read_before_and_after_wrap(self):
        for data, first, second in [(b"ab", bytes(3), b"\xa5" * 2), (b"abcd", b"abc", bytes(2))]:
            reader = cases.Decoder(cases.Trial("short", (data,), 11, 8), Counter())
            self.assertEqual(reader.read(cases.header(0, 5) + data)[1:],
                             (0, b"", "ReadError { step: Raw, source: EOF }"))
            self.assertEqual(reader.ring.data, second + b"\xa5" * 6 + first)
            self.assertEqual(reader.ring.tail(), 8)
            self.assertEqual(reader.state, 1)

    def test_exact_length_and_failed_read(self):
        reader, (seed, _, _) = self.trial("replicate")
        self.assertFalse(reader.read(seed)[3])
        self.assertEqual(reader.read(cases.header(2, 11) + b"incomplete")[1:],
                         (0, b"", "DecompressBlockError(BlockContentReadError(EOF))"))
        self.assertEqual(reader.loaded, seed[3:] + bytes(3))
        self.assertEqual(reader.ring.live, b"ZZZZ")
        self.assertEqual(reader.read(b"\x01\x00")[1:], (0, b"", "ReadError(EOF)"))
        self.assertEqual(reader.state, 1)


if __name__ == "__main__":
    unittest.main()
