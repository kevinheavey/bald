"""Pin partial writes, final padding rules and reused section state."""
from collections import Counter
import unittest

import ruzstd_huffman_cases as symbols
import ruzstd_literals_cases as cases


class Literals(unittest.TestCase):
    def test_all_header_sizes(self):
        for kind in (0, 1):
            for size, expected in ((0, 1), (31, 1), (32, 2), (4095, 2), (4096, 3), (0xfffff, 3)):
                raw = cases.packed(kind, size)
                h = cases.Header()
                self.assertEqual(h.parse(raw + b"z", Counter()), (expected, ""))
                self.assertEqual((h.kind, h.size, h.encoded, h.streams), (kind, size, None, 0))
        for kind in (2, 3):
            for form, width in enumerate((10, 10, 14, 18)):
                bound = 1 << width
                raw = cases.packed(kind, bound - 2, bound - 1, form=form)
                h = cases.Header()
                self.assertEqual(h.parse(raw + b"\x9f", Counter()), ((4 + 2 * width) // 8, ""))
                self.assertEqual((h.kind, h.size, h.encoded), (kind, bound - 2, bound - 1))
                self.assertEqual(h.streams, 4 if form else 1)
                with self.assertRaises(ValueError):
                    cases.packed(kind, bound, form=form)
                with self.assertRaises(ValueError):
                    cases.packed(kind, 0, bound, form=form)

    def test_reuse_after_short_header(self):
        h = cases.Header()
        h.parse(cases.packed(3, 509, 814, form=1), Counter())
        original = h.snapshot()
        self.assertIn("NotEnoughRemainingBits", h.parse(b"", Counter())[1])
        self.assertEqual(h.snapshot(), original)
        self.assertEqual(h.parse(b"\x0c\x04", Counter()), (3, "NotEnoughBytes { have: 2, need: 3 }"))
        self.assertEqual(h.kind, 0)
        self.assertEqual(h.snapshot()[1:], original[1:])
        self.assertEqual(h.parse(cases.packed(1, 17), Counter()), (1, ""))
        self.assertEqual((h.size, h.encoded, h.streams), (17, None, 4))

    @staticmethod
    def decode(case):
        h = cases.Header()
        if h.parse(case.raw, Counter())[1]:
            raise ValueError(case.raw)
        out = bytearray(case.prefix)
        status = h.decode(symbols.Table(), case.source, out, Counter())
        return status, bytes(out)

    def test_final_symbol(self):
        one, four = next(cases.simple())
        self.assertEqual(self.decode(one), ((3, ""), b"\0"))
        mismatch = (0, "BitstreamReadMismatch { read_til: -3, expected: -2 }")
        self.assertEqual(self.decode(four), (mismatch, b"\0"))
        tree = symbols.raw([1, 2])
        for i in range(4):
            groups = [b"\x03"] * 4
            groups[i] = b"\x02"
            case = cases.compressed(4, tree + cases.streams(groups), 2)
            self.assertEqual(self.decode(case), (mismatch, b"\1" * i + b"\0"))
            groups[i] = b"\0"
            case = cases.compressed(4, tree + cases.streams(groups), 1)
            self.assertEqual(self.decode(case), ((0, "ExtraPadding { skipped_bits: 9 }"), b"\1" * i))

    def test_jump_length_and_total(self):
        tree = symbols.raw([1, 2])
        short = cases.compressed(3, tree + b"\x00" * 5, 1)
        self.assertEqual(self.decode(short), ((0, "MissingBytesForJumpHeader { got: 5 }"), b""))
        over = cases.compressed(3, tree + b"\xff" * 7, 3, prefix=b"guard")
        self.assertEqual(self.decode(over),
                         ((0, "MissingBytesForLiterals { got: 1, needed: 196605 }"), b"guard"))
        count = cases.compressed(3, tree + cases.streams([b"\x03"] * 4), 2, prefix=b"a")
        self.assertEqual(self.decode(count),
                         ((0, "DecodedLiteralCountMismatch { decoded: 5, expected: 3 }"), b"a" + b"\x01" * 4))


if __name__ == "__main__":
    unittest.main()
