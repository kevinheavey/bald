"""Malformed transcript controls independent of a Rattle build."""
from collections import Counter
import unittest
import zlib

import zlib_roundtrip as rt


def event(tag, code, supplied, capacity, used, written, arg=0, message=None):
    size = rt.NO_MESSAGE if message is None else len(message)
    return rt.EVENT.pack(tag, code, arg, supplied, capacity, used, written, size) + (message or b"")


class RoundtripChecks(unittest.TestCase):
    def test_output_and_input_bounds(self):
        data = b"word" * 40
        wire = zlib.compress(data)
        case = rt.Case(data)
        size = len(data)
        used = len(wire)
        encoded = event(0, rt.END, size, used, size, used, 4)
        decoded = event(1, rt.END, used + 8, size, used, size)
        answer = bytes([255]) + rt.LENGTHS.pack(used, size) + wire + data
        good = encoded + decoded + answer
        self.assertEqual(rt.member(case, good, 0, data, Counter()), len(good))
        for wrong in (event(1, rt.END, used + 8, size, used + 1, size),
                      event(1, rt.END, used + 9, size, used, size),
                      event(1, rt.END, used - 1, size, used, size),
                      event(1, rt.END, used, size - 1, used, size),
                      event(1, rt.BUF, used, size, used, size),
                      event(1, rt.END, used, size, used, size, message=b"")):
            with self.assertRaises(ValueError):
                rt.member(case, encoded + wrong + answer, 0, data, Counter())
        for n in (0, 1, rt.EVENT.size - 1, rt.EVENT.size, len(good) - 1):
            with self.assertRaises(ValueError):
                rt.member(case, good[:n], 0, data, Counter())

    def test_bad_wrappers_and_extra_input(self):
        data = b"sample" * 67
        for wrapper, bits in enumerate([-15, 15, 31]):
            encoder = zlib.compressobj(wbits=bits)
            wire = encoder.compress(data) + encoder.flush()
            case = rt.Case(data, wrapper)
            rt.check_wire(case, wire, data)
            for wrong in (wire[:-1], wire + b"x", wire + wire):
                with self.assertRaises((ValueError, zlib.error)):
                    rt.check_wire(case, wrong, data)
            if wrapper:
                with self.assertRaises((ValueError, zlib.error)):
                    rt.check_wire(case, wire[:-1] + bytes([wire[-1] ^ 1]), data)

    def test_need_dictionary_retry_order(self):
        dictionary = b"dictionary"
        data = dictionary * 20
        encoder = zlib.compressobj(zdict=dictionary)
        wire = encoder.compress(data) + encoder.flush()
        size = len(data)
        n = len(wire)
        checksum = zlib.adler32(dictionary)
        case = rt.Case(data, dictionary=dictionary)
        head = (event(2, rt.OK, len(dictionary), 0, 0, 0, checksum)
                + event(0, rt.END, size, n, size, n, 4)
                + event(1, rt.NEED_DICT, n, size, 6, 0, checksum))
        failed = event(4, rt.DATA_ERROR, len(dictionary), 0, 6, 0)
        correct = event(4, rt.OK, len(dictionary), 0, 6, 0, checksum)
        tail = (event(1, rt.END, n - 6, size, n, size)
                + bytes([255]) + rt.LENGTHS.pack(n, size) + wire + data)
        good = head + failed + correct + tail
        self.assertEqual(rt.member(case, good, 0, data, Counter()), len(good))
        for wrong in (failed, correct, correct + failed, failed * 2 + correct,
                      failed + event(4, rt.OK, len(dictionary), 0, 6, 0, checksum ^ 1)):
            with self.assertRaisesRegex(ValueError, "dictionary"):
                rt.member(case, head + wrong + tail, 0, data, Counter())


if __name__ == "__main__":
    unittest.main()
