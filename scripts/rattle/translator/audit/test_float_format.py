import re
import unittest

import float_format as floats
import vector_words as words


class RoundTrip(unittest.TestCase):
    def test_boundaries_and_sign(self):
        for width, precision in [(32, 23), (64, 52)]:
            sign = 1 << (width - 1)
            inf = sign - (1 << precision)
            for bits, token in [(0, b"0.0"), (sign, b"-0.0"), (inf, b"inf"), (inf | sign, b"-inf"),
                                (inf + 1, b"NaN"), (inf + 1 | sign, b"NaN")]:
                self.assertTrue(floats.round_trip(width, bits, token))
                self.assertFalse(floats.round_trip(width, bits, b"1.0"))
            self.assertFalse(floats.round_trip(width, sign, b"0.0"))
        for width, bits, text in [(32, 1, b"1e-45"), (64, 1, b"5e-324"),
                                  (32, 1 << 23, b"1.1754944e-38"), (64, 1 << 52, b"2.2250738585072014e-308"),
                                  (32, 0x7f7fffff, b"3.4028235e38"),
                                  (64, 0x7fefffffffffffff, b"1.7976931348623157e308")]:
            self.assertTrue(floats.round_trip(width, bits, text))
            self.assertFalse(floats.round_trip(width, bits + 1, text))

    def test_power_of_two_midpoints_and_odd_ties(self):
        one = 0x3f800000
        for adjacent, midpoint in [(-1, b"0.9999999701976776123046875"), (1, b"1.000000059604644775390625")]:
            self.assertTrue(floats.round_trip(32, one, midpoint))
            self.assertFalse(floats.round_trip(32, one + adjacent, midpoint))
        for bad in [b"0.99999997", b"1.00000006", b"-1.0", b"1e0000", b"1.0\r", b"inf", b"nan"]:
            self.assertFalse(floats.round_trip(32, one, bad))
        self.assertTrue(floats.round_trip(32, one + 1, b"1.00000006"))

    def test_coverage(self):
        records = floats.cases()
        self.assertEqual(len(records), 111616)
        for width, (precision, exponent) in floats.SPECS.items():
            headers = {b >> precision for w, b in records if w == width}
            self.assertEqual(headers, set(range(1 << (exponent + 1))))
        controls = re.findall(r"(\d+) => shifts::<(\d+)>\(x, p\),", words.program())
        self.assertEqual(controls, [(str(n), str(n)) for n in range(256)])
