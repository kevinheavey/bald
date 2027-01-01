import unittest

import codec_cache as driver
import codec_cache_cases as cases


class CacheRecordTests(unittest.TestCase):
    def test_independent_runs_accept_repeated_and_zero_length_ranges(self):
        fields = cases.ref(0, 3) + cases.literal(b"") + cases.ref(3, 0) + cases.ref(1, 2)
        wire = cases.record(5, fields)
        self.assertEqual(cases.decode(b"abc", wire, 5),
                         cases.Receipt(cases.OK, len(wire), b"abcbc", b"\1\0\1\1"))
        self.assertEqual(cases.decode(b"abc", wire, 6), cases.Receipt(cases.HEADER))
        self.assertEqual(cases.decode(b"abc", wire + cases.ref(4, 0), 5).code, cases.BAD)

    def test_short_and_invalid_fields_retain_the_same_prefix(self):
        head = cases.record(4, cases.literal(b"abc"))
        short = cases.decode(b"xy", head, 1)
        self.assertEqual(short, cases.Receipt(cases.SHORT, len(head), b"abc", b"\0"))
        for trailer in (b"\xff", b"\1", b"\x02" + cases.word(0), cases.literal(b"!!"), cases.ref(2, 1)):
            bad = cases.decode(b"xy", head + trailer, 1)
            self.assertEqual(bad, cases.Receipt(cases.BAD, len(head), b"abc", b"\0"))
            self.assertEqual(bad.response(False), short.response(False))
            self.assertNotEqual(bad.response(True), short.response(True))

    def test_allocation_and_body_limits(self):
        header = cases.record(4096, b"")
        self.assertEqual(cases.announced(0, header, 5), 4096)
        self.assertEqual(cases.announced(0, cases.record(4097, b""), 5), cases.MAX)
        self.assertEqual(cases.announced(0, header + bytes(4092), 5), 4096)
        self.assertEqual(cases.announced(0, header + bytes(4093), 5), cases.MAX)
        last = (cases.MAX - 4096) // 2
        self.assertEqual(cases.announced(last, header, 5), 4096)
        self.assertEqual(cases.announced(last + 1, header, 5), cases.MAX)

    def test_source_validation_and_mutations(self):
        checked = driver.client(True)
        self.assertIn("fn unpack(", checked)
        self.assertIn("records::reconstruct(", checked)
        self.assertNotIn("records::", driver.client(False))
        self.assertEqual(len(driver.MUTATIONS), 24)
        for _, before, after, _ in driver.MUTATIONS:
            self.assertEqual((driver.LIB / "lib.rt").read_text().count(before), 1)
            self.assertNotEqual(before, after)
