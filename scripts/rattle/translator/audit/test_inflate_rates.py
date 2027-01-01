"""The time trials must check the same driver and result protocol as the unproved runs."""
import unittest
import zlib

from deflate_cases import exact
import inflate_rates
from shard_cases import HEADER, SHARD, REQUEST
import zlib_stream


class Timed(unittest.TestCase):
    def test_release_source(self):
        split = b"fn fast_zlib_member("
        code = inflate_rates.source()
        self.assertEqual(code.count(split), 1)
        self.assertEqual(code.split(split)[1], zlib_stream.source().split(split)[1])
        self.assertNotIn(b"libdeflate", code)
        self.assertIn(b"InflateFlush::NoFlush", code)

    def test_trial_inputs(self):
        data = bytes(range(256)) * (SHARD // 256 + 1)
        samples = list(inflate_rates.cases(data, zlib.compress(data), zlib.compress(data, 0)))
        self.assertEqual(len({c.name for c, _ in samples}), 9)
        self.assertEqual(REQUEST.size, 40)
        for case, rounds in samples:
            request = case.request(rounds)
            self.assertEqual(request[0], case.op)
            self.assertEqual(request[3], rounds)
            self.assertEqual(int.from_bytes(request[8:16], "little"), len(case.plain))
            self.assertEqual(case.wire, request[40:])
            case.validate(HEADER.pack(0, case.first, case.second), case.plain)
            if case.op in (2, 3):
                with self.assertRaises(zlib.error):
                    zlib.decompress(case.wire)
            else:
                self.assertEqual(exact(case.wire[:case.first], 15), case.plain)
                self.assertEqual(len(case.plain), case.second)
                self.assertEqual(case.first < len(case.wire), case.name == "dwarf-suffix")
