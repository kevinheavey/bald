"""Boundary tests for the assembly client's calling convention and arithmetic."""
import re
import unittest

import adler_assembly as asm


class Machine(unittest.TestCase):
    def test_groups(self):
        step = 32 * 173
        for align in range(32):
            prefix = (32 - align) % 32
            for n in (0, prefix, prefix + 31):
                self.assertEqual(asm.groups(n, align), [])
            for count in (1, 2, 7):
                for extra in (-1, 0, 31, 32, 33):
                    groups = asm.groups(prefix + count * step + extra, align)
                    self.assertEqual(sum(groups), count * 173 + extra // 32)
                    self.assertEqual(groups[:-1], [173] * (len(groups) - 1))
                    self.assertIn(groups[-1], range(1, 174))

    def test_quotient_boundaries(self):
        # Check both endpoints of every quotient interval in u32. A rounded
        # multiplier close to the correct one can pass short checksum tests.
        raw = (asm.CASE / "Code.antt").read_text()
        inverse, = re.findall(r"mov r9 \(imm (\d{9,})\)", raw)
        shift, = re.findall(r"shr r10 (\d+)", raw)
        inverse, shift = int(inverse), int(shift)
        self.assertEqual(inverse, ((1 << shift) + 65520) // 65521)
        for base in range(0, 1 << 32, 65521):
            for value in (base, min(base + 65520, (1 << 32) - 1)):
                quotient = (value * inverse) >> shift
                self.assertEqual(quotient, value // 65521)
                self.assertLess(value * inverse, 1 << 64)

    def test_machine_mutations_change_one_instruction(self):
        raw = (asm.CASE / "Code.antt").read_text()
        for old, new, _ in asm.MUTATIONS:
            self.assertEqual(raw.count(old), 1)
            self.assertNotEqual(old, new)
        taps = raw.split("taps = [", 1)[1].split("]", 1)[0]
        self.assertEqual(list(map(int, taps.split(","))), list(range(32, 0, -1)))

    def test_reference_is_the_checked_kernel(self):
        raw = (asm.CASE / "Helper.rt.in").read_text()
        self.assertEqual(raw.count("helper_32_bytes(adler0, adler1, src)"), 1)
        self.assertIn('for "x86-64-v3"', raw)
        for text in ("specs.first adler0", "specs.second adler0 adler1", "taps.now ≡ specs.coefficients"):
            self.assertIn(text, raw)


if __name__ == "__main__":
    unittest.main()
