"""Boundary descriptions and exact response bytes for the two FSE exits."""
from collections import Counter
from struct import pack
import unittest

import ruzstd_fse_cases as fse
import ruzstd_weights as weights
import zstd_native_cases as native


class Fixture:
    @staticmethod
    def checksum(data, size):
        if len(data) != size:
            raise ValueError(size)
        return 0xb4ad7543


class Weights(unittest.TestCase):
    def test_two_interleaved_readers(self):
        for total in range(252, 260):
            raw = weights.description(total)
            self.assertEqual(raw[0], len(raw) - 1)
            self.assertEqual(fse.parse(raw[1:], 6, 255, Counter()), (5, [16, 16], 2, ""))
            # Read the marker, starting states, then transitions from the high end.
            binary = bin(int.from_bytes(raw[3:], "little"))[2:]
            self.assertEqual(binary[:11], "11110111111" if total == 257 else "1" * 11)
            self.assertEqual(binary[11:], "1" * (total - 2))
        for n in (251, 260):
            with self.assertRaises(ValueError):
                weights.description(n)

    def test_tables_and_guards(self):
        for n in range(252, 260):
            f = weights.frame(Fixture(), n)
            ok = n in (252, 254, 255, 256, 257)
            self.assertEqual(f.accepted_native, n in (252, 254, 255))
            self.assertEqual(f.plain, bytes([n % 256]) * 96 if ok else None)
            self.assertEqual(bool(f.error), not ok)
            self.assertEqual(f.wire[-4:], pack("<I", f.checksum))
            self.assertEqual(f.wire[6] & 7, 5)
            self.assertEqual(int.from_bytes(f.wire[6:9], "little") >> 3, len(f.wire) - 13)
            self.assertEqual(f.wire[12:12 + len(weights.description(n))], weights.description(n))
            body = f.plain if ok else b"\xa7" * 96
            for corrupt in (False, True):
                self.assertEqual(weights.answer(f, True, corrupt, 41),
                                 bytes([ok and not corrupt, 0xa7]) + body + b"\xa7")
                frame = weights.answer(f, False, corrupt, 41)
                self.assertEqual(frame[-98:], b"\xa7" + body + b"\xa7")
                self.assertEqual(frame[0], int(not ok))
                if ok:
                    stored = f.checksum ^ (int(corrupt) << 24)
                    state = pack(weights.STATE, 1, len(f.wire), 1, 0, 0, 1, stored, 1, f.checksum)
                    self.assertEqual(frame[13:-98], state)
                else:
                    self.assertIn(f.error.encode(), frame)
                    self.assertIn(pack(weights.STATE, 0, 9, 0, 0, 0, 0, 0, 1, 41), frame)

    def test_bald_native_routes(self):
        for size, route in ((4096, 1), (128 << 10, 2), (4 << 20, 1)):
            for n in (255, 256, 257, 258):
                f = weights.frame(Fixture(), n, size)
                self.assertEqual(native.native(size, len(f.wire)), route)
                self.assertEqual(len(f.plain or b""), size if n < 258 else 0)
                self.assertEqual(f.blocks, 33 if size == 4 << 20 else 2)
        with self.assertRaises(ValueError):
            weights.frame(Fixture(), 255, 4097)


if __name__ == "__main__":
    unittest.main()
