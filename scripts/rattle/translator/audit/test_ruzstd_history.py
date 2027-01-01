"""Exercise history boundaries without depending on a Cargo registry or the proof toolchain."""
from collections import Counter
import unittest

import ruzstd_history_cases as cases
import ruzstd_history_source as source


def model(cap, head, used, **kwargs):
    return cases.Model(cases.Case("test", bytes(range(cap)), head, used, ((0, 0, 0),), **kwargs), Counter())


class History(unittest.TestCase):
    def test_zero_length_overshoot_and_one_past_source(self):
        a = model(64, 0, 16)
        a.apply(cases.WITHIN, 0, 0)
        self.assertEqual(a.data, bytes(range(16)) * 2 + bytes(range(32, 64)))
        self.assertEqual(a.tail(), 16)
        self.assertEqual(a.stats["empty_vector"], 1)
        b = model(64, 48, 32)
        b.apply(cases.WITHIN, 16, 0)
        self.assertEqual(b.stats["source_at_end"], 1)
        self.assertEqual(b.data, bytes(range(64)))
        b.apply(cases.WITHIN, 16, 1)
        self.assertEqual(b.data[16:32], bytes(range(16)))
        self.assertEqual(b.tail(), 17)

    def test_boundary_splits(self):
        read = model(64, 60, 24)
        read.apply(cases.WITHIN, 0, 17)
        self.assertEqual(read.stats["wrap_read"], 1)
        self.assertEqual(read.live[-17:], bytes(range(60, 64)) + bytes(range(13)))
        self.assertEqual(read.data[24:40], bytes(range(16)))
        write = model(64, 36, 24)
        write.apply(cases.WITHIN, 0, 17)
        self.assertEqual(write.stats["wrap_write"], 1)
        self.assertEqual(write.live[-17:], bytes(range(36, 53)))
        self.assertEqual(write.data[:16], bytes(range(40, 56)))
        self.assertEqual(write.tail(), 13)

    def test_exact_when_rounding_would_overread_or_overwrite(self):
        for used in (17, 40):
            buf = model(64, 0, used)
            buf.apply(cases.WITHIN, 0, 17)
            self.assertEqual(buf.stats["exact"], 1)
            self.assertEqual(buf.stats["extra_bytes"], 0)
            self.assertEqual(buf.data[used:used+17], bytes(range(17)))
            self.assertEqual(buf.data[used+17:], bytes(range(used+17, 64)))

    def test_overlap(self):
        buf = model(64, 62, 3)
        buf.apply(cases.REPEAT, 3, 60)
        self.assertEqual(buf.live, bytes([62, 63, 0]) * 21)
        self.assertEqual(buf.stats["overlap"], 19)
        self.assertEqual(buf.tail(), 61)
        self.assertEqual(buf.counter, 60)

    def test_dictionary_boundary(self):
        buf = model(65, 60, 4, dictionary=b"dictionary", count=32, window=32)
        self.assertEqual(buf.repeat(11, 2), (cases.OK, 0, 0, ""))
        self.assertEqual(buf.live[-2:], b"ti")
        self.assertEqual(buf.counter, 32)
        self.assertEqual(buf.repeat(12, 7), (cases.OK, 0, 0, ""))
        self.assertEqual(buf.live[-7:], b"ionary<")
        self.assertEqual(buf.counter, 39)
        state = (bytes(buf.data), buf.counter, buf.tail())
        self.assertEqual(buf.repeat(15, 6), (cases.DISTANT, 15, 13, "offset: 15 bigger than buffer: 13"))
        self.assertEqual((bytes(buf.data), buf.counter, buf.tail()), state)

    def test_dictionary_error_even_with_empty_request(self):
        buf = model(64, 32, 3, dictionary=b"abc")
        result = buf.apply(cases.REPEAT, 7, 0)
        self.assertEqual(cases.ANSWER.unpack_from(result)[:5], (cases.SHORT, 3, 4, 0, 35))
        self.assertEqual(result[cases.ANSWER.size:-64], b"Need 4 bytes from the dictionary but it is only 3 bytes long")
        self.assertEqual(result[-64:], bytes(range(64)))

    def test_invalid_fixture(self):
        with self.assertRaises(ValueError):
            cases.data([])
        for head, used in ((0, 32), (32, 0), (-1, 2), (3, -2)):
            with self.assertRaises(ValueError):
                model(32, head, used)
        for op, arg, n in ((2, 0, 1), (0, 16, 1), (0, -1, 0), (1, 0, 7), (1, 1, 16), (1, 1, -1)):
            with self.assertRaises(ValueError):
                model(32, 16, 16).apply(op, arg, n)
        with self.assertRaises(ValueError):
            model(32, 16, 16, count=(1 << 64) - 1).apply(cases.REPEAT, 1, 1)

    def test_ambiguous_projection(self):
        stub = "    pub unsafe fn copy() {\n    }\n"
        self.assertEqual(source.functions(stub, "copy"), stub)
        for wrong in ("", stub * 2):
            with self.assertRaises(ValueError):
                source.functions(wrong, "copy")


if __name__ == "__main__":
    unittest.main()
