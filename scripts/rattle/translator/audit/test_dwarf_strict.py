"""Check direct header coverage and the two different consumers of one ELF input."""
from collections import Counter
from hashlib import sha256
from struct import pack, unpack_from
import unittest

import dwarf_bound as bound
import dwarf_cases as dwarf
import dwarf_segments as segments
import dwarf_strict as strict
import shard_cases as pool


class Validator(unittest.TestCase):
    def test_guard(self):
        coverage = Counter()
        windows = set()
        for wire, limit, accept in bound.headers():
            self.assertTrue(0 <= limit < 1 << 64)
            expected = single = False
            if len(wire) > 4:
                d = wire[4]
                single = bool(d & 32)
                if single:
                    start = 5 + (0, 1, 2, 4)[d & 3]
                    width = 1 << (d >> 6)
                    if len(wire) >= start + width:
                        size, = unpack_from("<" + {1: "B", 2: "H", 4: "I", 8: "Q"}[width], wire, start)
                        expected = size + 256 * (width == 2) <= limit
                elif len(wire) > 5:
                    windows.add((d, wire[5]))
                    expected = wire[5] <= 13 << 3
            self.assertEqual(accept, expected, (wire, limit))
            coverage[single, accept] += 1
        self.assertEqual(coverage, {(False, False): 19461, (False, True): 13440,
                                    (True, True): 2176, (True, False): 1792})
        self.assertEqual(len(windows), 128 * 256)

    def test_segment(self):
        magic = bytes.fromhex("28 b5 2f fd")
        # Seed-zero XXH64 on "abc" has low word ad770999.
        raw = segments.frame(b"abc", 1, 0, 3, 0, 0xAD770999, False)
        self.assertEqual(raw, magic + b"\x24\x03\x19\0\0abc" + pack("<I", 0xAD770999))
        run = segments.frame(b"a" * 257, 2, 4, 257, 1, None, True)
        self.assertEqual(run, magic + b"\x63" + pack("<IH", 1, 1) + b"\x0b\x08\x00a")
        for value, rle in [(b"", False), (b"ab", True), (b"a" * 131073, False)]:
            with self.assertRaises(ValueError):
                segments.frame(value, 4, 0, len(value), 0, None, rle)
        for width, size in [(1, 256), (2, 255), (2, 65792), (4, 1 << 32)]:
            with self.assertRaises(OverflowError):
                segments.frame(b"a", width, 0, size, 0, None, False)

    def test_same_payload(self):
        for size, identifier in [(2, 0), (3, 0), (4, 0), (3, 1)]:
            wire = segments.frame(b"abc", 1, 1, size, identifier, None, False)
            accepted = not identifier and size <= 3
            item = segments.Segment("input", wire, b"abc", accepted, bool(identifier))
            obj = item.expansion()
            case = item.read()
            self.assertEqual(case.wire, pack("<3Q", 2, 3, 8) + wire)
            self.assertIn(dwarf.block(case.wire), obj.args)
            self.assertEqual(obj.expected.startswith(dwarf.status(1)), accepted)
            self.assertEqual(item.direct().remainder, 0 if accepted else 3)
            if not accepted:
                self.assertTrue(obj.expected.startswith(dwarf.status(dwarf.BAD_STREAM[2])))
            if identifier:
                case.validate(pool.HEADER.pack(pool.OWNED, 0, 0) + segments.MISSING.encode(), b"")
                with self.assertRaises(ValueError):
                    case.validate(pool.HEADER.pack(pool.OWNED, 0, 0) + b"zstd: dictionary", b"")
            else:
                case.validate(pool.HEADER.pack(0, 8, 0), b"abc")
                with self.assertRaises(ValueError):
                    case.validate(pool.HEADER.pack(0, 8, 0), b"ab")

    def test_extraction(self):
        code = strict.client()
        self.assertEqual(sha256(code.encode()).hexdigest(),
                         "cab757dc4ed69132b8fd22744c30649acb391ed0a96da841990f59d6def0cbdf")
        self.assertEqual(code.count(strict.source.sources()["compression/codec"]), 1)
        rust, checked, contracted = bound.clients(code)
        region, body = bound.guard(code)
        self.assertEqual(len(bound.mutations()), 6)
        for _, old, new, _ in bound.mutations():
            self.assertEqual(contracted.count(old), 1)
            self.assertNotIn(new, contracted)
        for component in (rust, checked):
            self.assertIn("dwindow::permits(stream, data.len())", component)
            self.assertNotIn(region, component)
            for expected in ["frame.read(&mut [0])", "get_calculated_checksum()", "TINFLStatus::Done",
                             "compress_to_output(", "expanded DWARF exceeds input size"]:
                self.assertEqual(component.count(expected), 1)
        self.assertIn(body, rust)
        self.assertIn(body, contracted)
        for changed in (code + region, code.replace(region, ""), code.replace(region, region.replace("len", "size"))):
            with self.assertRaises(ValueError):
                bound.clients(changed)


if __name__ == "__main__":
    unittest.main()
