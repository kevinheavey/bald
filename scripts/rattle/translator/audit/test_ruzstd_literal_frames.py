"""Check literal stream packing independently of the full program."""
from collections import Counter
import unittest

import ruzstd_huffman_cases as huffman
import ruzstd_literal_frames as frames
import ruzstd_literals_cases as literals


class FrameLiteralsTests(unittest.TestCase):
    def test_symbol_order(self):
        self.assertEqual(frames.encode(b""), b"\1")
        self.assertEqual(frames.encode(b"\0\1\2"), b"\x25")
        table = huffman.Table()
        self.assertEqual(table.build(frames.TREE, Counter()), (2, ""))
        for n in range(128, 132):
            data = (bytes([2, 1, 0]) * 45)[:n]
            for form in range(4):
                parts = frames.parts(data, form)
                self.assertEqual(len(parts), 4 if form else 1)
                decoded = bytearray()
                for i, src in enumerate(parts):
                    self.assertEqual(literals.read_codes(table, src, decoded, Counter()), 0)
                    self.assertEqual(len(decoded), min((i + 1) * ((n + 3) // 4), n) if form else n)
                self.assertEqual(decoded, data)

    def test_compatibility_cases(self):
        examples = [x for x in frames.sessions() if x.different]
        self.assertEqual({x.name for x in examples}, {"one_extra", "unbalanced"})
        for example in examples:
            chunk, = example.chunks
            header = literals.Header()
            n, error = header.parse(chunk.body, Counter())
            self.assertFalse(error)
            result, stats = bytearray(), Counter()
            consumed, error = header.decode(huffman.Table(), chunk.body[n:], result, stats)
            self.assertEqual((n + consumed + 1, error), (len(chunk.body), ""))
            self.assertEqual(result, chunk.decoded)
            self.assertEqual(stats["one_overread"], int(example.name == "one_extra"))
            self.assertEqual(stats["stream3"], int(example.name == "unbalanced"))

    def test_intervening_blocks(self):
        raw, rle, literal, run = list(frames.intermediates())
        self.assertEqual((raw.kind, rle.kind, literal.kind, run.kind), (0, 1, 2, 2))
        self.assertEqual((raw.decoded, rle.decoded), (literal.decoded, run.decoded))
        for item in (raw, rle, literal, run):
            for last in (False, True):
                size = len(item.decoded) if item.kind == 1 else len(item.body)
                self.assertEqual(int.from_bytes(item.wire(last)[:3], "little"),
                                 size * 8 + item.kind * 2 + int(last))


if __name__ == "__main__":
    unittest.main()
