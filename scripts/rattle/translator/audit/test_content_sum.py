"""Guard the checked byte view, full XXH64 output and paired frame cases."""
from struct import pack
import unittest
from unittest.mock import patch

import content_cases as cases
import content_frames as frames
import content_sum as checksum


class ContentSumChecks(unittest.TestCase):
    def test_layout_prefix_value_and_short_debug(self):
        values = [(96, 0xFFFF_FFFF_1234_5678, 0x1234_5678), (97, 0x1234_5678, 0xABCD_ABCD_FFFF_FFFF)]
        heading = pack("<QQ", 88, 8)
        first = pack("<QQ", *values[0][1:])
        second = pack("<QQ", *values[1][1:])
        debug = b"Hasher { seed: 0 }"
        reply = heading + first + pack("<I", len(debug)) + debug + second
        cases.validate(reply, values)
        for pos in (0, 8, 16, 23, 24, 31, 32, 35, 36, len(reply) - 9, len(reply) - 1):
            changed = bytearray(reply)
            changed[pos] ^= 1
            with self.assertRaises(ValueError):
                cases.validate(changed, values)
        for n in range(len(reply)):
            with self.assertRaises(ValueError):
                cases.validate(reply[:n], values)
        with self.assertRaises(ValueError):
            cases.validate(reply + b"\0", values)

    def test_checked_input_boundaries(self):
        split = set()
        offsets = set()
        seeds = set()
        for seed, data, i, stride, offset in cases.samples():
            self.assertTrue(0 <= i <= len(data))
            self.assertTrue(0 <= offset < 32 and stride > 0)
            if len(data) == 161:
                split.add(i)
            if len(data) == 262177:
                offsets.add(offset)
            seeds.add(seed)
        self.assertLessEqual(set(range(33)) | {161}, split)
        self.assertEqual(offsets, set(range(32)))
        self.assertLessEqual({0, 1, (1 << 64) - 1}, seeds)
        with self.assertRaises(ValueError):
            checksum.project("struct BufferData(Lanes);")

    @patch.object(frames.cases, "frame", side_effect=(b"Aabcd", b"Bcdef"))
    def test_both_frame_checksums(self, _):
        rows = list(frames.trailers())
        self.assertEqual(len(rows), 73)
        self.assertEqual(len({row.name for row in rows}), 73)
        self.assertEqual(rows[0].expected[1], 1)
        plain = rows[0].args[4:]
        self.assertEqual(plain, b"AabcdBcdef")
        changed = set()
        short = set()
        for row in rows[1:]:
            found = row.args[4:]
            self.assertEqual(row.expected[1], 0)
            if row.name.startswith("missing-"):
                short.add(row.name)
                self.assertLess(len(found), len(plain))
                continue
            delta = int.from_bytes(found, "little") ^ int.from_bytes(plain, "little")
            self.assertEqual(delta.bit_count(), 1)
            changed.add(delta.bit_length() - 1)
        self.assertEqual(len(short), 8)
        self.assertEqual(changed, set(range(8, 40)) | set(range(48, 80)))


if __name__ == "__main__":
    unittest.main()
