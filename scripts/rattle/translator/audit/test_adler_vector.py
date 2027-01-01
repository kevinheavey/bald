"""Regression checks for the strict AVX2 proof inputs and result stream."""
import struct
import unittest
import zlib

import adler_vector_cases as cases
import adler_vector_source as source


class VectorAdlerChecks(unittest.TestCase):
    def test_prefix_and_tail(self):
        seen = set()
        small = set()
        for seed, raw, align, count in cases.samples():
            start = min(-align % 32, len(raw))
            n, tail = divmod(len(raw) - start, 32)
            seen.add((n, start, tail))
            if count == 1 and seed == 0xffff_ffff and len(raw) < 66:
                small.add((len(raw), align))
        for n in (0, 1, 2, 173, 174):
            self.assertTrue(all((n, a, b) in seen for a in range(32) for b in range(32)))
        self.assertEqual(len(small), 66 * 32)

    def test_reply(self):
        rows = [(0xffff_ffff, b"", 31, 2), (1, b"abc", 1, 1), (1, b"\xff" * 5552, 0, 7)]
        _, expected = cases.data(rows)
        self.assertEqual(expected, struct.pack("<III", 0xffff_ffff, zlib.adler32(b"abc"),
                                               zlib.adler32(b"\xff" * (7 * 5552))))
        cases.validate(expected, expected)
        for bad in (expected[1:], expected + b"\0", expected[:8] + bytes(4)):
            with self.assertRaises(ValueError):
                cases.validate(bad, expected)
        for rows in ([], [(1, b"x", -1, 1)], [(1, b"x", 32, 1)], [(1, b"x", 1, 0)]):
            with self.assertRaises(ValueError):
                cases.data(rows)

    def test_same_statement_as_scalar_checksum(self):
        specs = source.contracts()
        self.assertEqual(len(specs), 19)
        self.assertEqual(specs["adler32_avx2_help"], source.scalar.CONTRACTS["adler32_rust"].replace("buf.", "src."))
        self.assertIn("length src.now ≤ 173", specs["helper_32_bytes"])
        self.assertIn("basics.nested.flattened src.now", specs["helper_32_bytes"])
        template = (source.ROOT / "src/compression/adler.rs.in").read_text()
        for name in specs:
            if name.startswith("_mm"):
                self.assertEqual(template.count(f"fn {name}("), 1)

    def test_constant_views(self):
        declarations = ("const fn __m256i_literal() {}\n"
                        "const DOT2V: __m256i = __m256i_literal([7; 32]);\n"
                        "const DOT3V: __m256i = __m256i_literal([8; 32]);\n"
                        "const ZERO: __m256i = __m256i_literal([0; 32]);\n"
                        "const PERM_VEC: __m256i = __m256i_literal([5; 32]);\n")
        reads = "(DOT2V, DOT3V, ZERO, PERM_VEC, ZERO)"
        staged = source.constants(declarations + reads)
        self.assertIn("const ZERO: [u8; 32] = [0; 32];", staged)
        self.assertEqual(staged.count("__m256i_literal(ZERO)"), 2)
        self.assertIn("u32x8::from_le_bytes", staged)
        for changed in (reads + " ZERO", reads.replace("DOT3V", ""), ""):
            with self.assertRaises(ValueError):
                source.constants(declarations + changed)
        with self.assertRaises(ValueError):
            source.packed(declarations)


if __name__ == "__main__":
    unittest.main()
