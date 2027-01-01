"""Forward reader positions, error priority and real FSE call-site filters."""
from collections import Counter
import struct
import unittest

from ruzstd_bits_frames import forward_counts
import ruzstd_forward_cases as cases
import ruzstd_forward_source as source


class Forward(unittest.TestCase):
    def test_little_endian_and_rewind(self):
        counts = Counter()
        out = cases.session(b"\x91\x3c", [(0, 4), (0, 8), (1, 1), (0, 5), (1, 16), (0, 0)], counts)
        self.assertEqual(list(struct.iter_unpack("<BQQQI", out)), [
            (0, 1, 4, 12, 0), (0, 0xc9, 12, 4, 0), (2, 0, 11, 5, 0), (0, 7, 16, 0, 0),
            (2, 0, 0, 16, 0), (0, 0, 0, 16, 0)])
        self.assertEqual(counts, {"reads": 4, "return": 2, "zero": 1})

    def test_error_priority_and_recovery(self):
        counts = Counter()
        out = cases.session(b"\xa7", [(0, 65), (0, 9), (0, 8)], counts)
        for text in (b"Cant serve this request. The reader is limited to 64 bits, requested 65 bits",
                     b"Can't read 9 bits, only have 8 bits left"):
            record = struct.pack("<BQQQI", 1, 0, 0, 8, len(text)) + text
            self.assertTrue(out.startswith(record))
            out = out[len(record):]
        self.assertEqual(struct.unpack("<BQQQI", out), (0, 0xa7, 8, 0, 0))
        self.assertEqual(counts, {"reads": 1, "short": 1, "too_many": 1})

    def test_invalid_and_panicking_commands(self):
        for data, steps, _ in cases.panics():
            with self.assertRaisesRegex(ValueError, "rewind before start|zero read at EOF"):
                cases.session(data, steps, Counter())
        for cmd in ((0, -1), (1, cases.MAX + 1), (2, 1)):
            with self.assertRaises(ValueError):
                cases.session(b"abc", [cmd], Counter())

    def test_coverage(self):
        _, _, stats = cases.data(cases.cases())
        for field in ("zero", "reads", "return", "too_many", "short", "aligned64", "unaligned64"):
            self.assertGreater(stats[field], 0)
        self.assertEqual(stats["steps"], sum(stats[k] for k in ("reads", "return", "too_many", "short")))

    def test_annotation(self):
        names = ("new", "bits_left", "bits_read", "return_bits", "get_bits")
        methods = "".join(f"    pub fn {name}() {{\n        test_{name}();\n    }}\n" for name in names)
        raw = methods + source.STD + "impl Error {}\n"
        active = source.annotate(raw, source.PREFIX)
        self.assertNotIn(source.STD, active)
        self.assertIn("impl Error {}", active)
        self.assertEqual(active.count("total_if"), 5)
        self.assertIn("types.bit_io-bit_reader-GetBitsError.TooManyBits", active)
        for name in names:
            self.assertEqual(active.count(f"test_{name}();"), 1)
        for changed in (methods, raw + source.STD, raw + methods, raw.replace("get_bits", "different")):
            with self.assertRaises(ValueError):
                source.annotate(changed, "")

    def test_read_sites(self):
        hits = ["fse", "forward 2 0 999", "forward 4 0 14", "forward 6 4 18", "forward 5 9 18",
                "forward 3 15 18", "forward 4 0 14", "forward 6 4 18"]
        self.assertEqual(forward_counts(hits, {14, 18}), {"tables": 2, "rewinds": 1, "other": 1, "fields": 6})
        for more in (["forward 6 0 14"], ["forward 5 8 18"], ["forward 11 10 18"]):
            with self.assertRaises(ValueError):
                forward_counts(hits + more, {14, 18})
        with self.assertRaises(ValueError):
            forward_counts(hits[:4], {14, 18})
        with self.assertRaises(ValueError):
            forward_counts(hits, {18})


if __name__ == "__main__":
    unittest.main()
