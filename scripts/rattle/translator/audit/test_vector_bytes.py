import re
import unittest

from vector_bytes import check_operations, code_hashes, compare, program


class ByteOperations(unittest.TestCase):
    def test_kernel_comparison_uses_exact_symbol_extents(self):
        names = ["move128", "move256", "extracts", *(f"controls#{i:x}" for i in range(256))]
        rows = [f"{0x100 + i * 2:x} 2 T byte_ops::{name}" for i, name in enumerate(names)]
        listing = "\n".join(rows)
        machine = b"AB" * len(rows)
        expected = code_hashes(machine, 0x100, listing)
        altered = code_hashes(machine[:-1] + b"C", 0x100, listing)
        self.assertEqual([k for k in expected if expected[k] != altered[k]], ["controls#ff"])
        self.assertEqual(compare(expected, altered),
                         dict(identical_bytes=258, shorter=0, same_size=259, longer=0))
        with self.assertRaises(ValueError):
            compare(expected, {**altered, "unexpected": (5, "abc")})
        for invalid in [rows[:-1], rows[1:], rows + rows[:1], rows + ["001 2 t byte_ops::controls#abc"]]:
            with self.assertRaises(ValueError):
                code_hashes(machine, 0x100, "\n".join(invalid))
        with self.assertRaises(ValueError):
            code_hashes(machine[:-1], 0x100, listing)

    def test_all_immediates_and_extracts(self):
        source = program()
        self.assertNotIn("@", source)
        self.assertEqual([int(v) for v in re.findall(r"=> controls::<(\d+)>", source)], list(range(256)))
        for op, n in [("_mm_extract_epi8", 16), ("_mm256_extract_epi8", 32), ("_mm256_extract_epi64", 4)]:
            self.assertEqual([int(v) for v in re.findall(rf"{op}::<(\d+)>", source)], list(range(n)))

    def test_missing_or_split_hot_path_is_rejected(self):
        expected = ["vpsrlw", "vpalignr", "vpshufb", "vpunpcklbw", "vpunpckhbw"]
        for width, reg, count in ((128, "xmm", 3), (256, "ymm", 5)):
            body = "  123: vzeroupper\n" + "".join(
                f"   10:\t{op} %{reg}1,%{reg}0,%{reg}2\n" for op in expected[:count])
            self.assertEqual(len(check_operations(width, body)), count)
            with self.assertRaises(ValueError):
                check_operations(width, "  a0: ud2\n" + body)
            for op in expected[:count]:
                with self.assertRaises(ValueError):
                    check_operations(width, body.replace(op, "nop"))
            other = "xmm" if reg == "ymm" else "ymm"
            with self.assertRaises(ValueError):
                check_operations(width, body + f"   12: vpshufb %{other}0,%{other}1,%{other}2\n")
