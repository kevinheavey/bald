"""Wire checks for the complete decoder, saved cursor and upstream test peer."""
from collections import Counter
from hashlib import sha256
from struct import calcsize, pack, unpack_from
import unittest

import ruzstd_steps as steps
import ruzstd_upstream as tests


class Reference:
    @staticmethod
    def checksum(plain, n):
        # Low half of the seed-zero XXH64 vectors. This particular
        # one-block schedule either delivers all three bytes or none.
        return {b"": 0x51D8E999, b"abc": 0xAD770999}[plain[:n]]


class Frames(unittest.TestCase):
    def test_trailer_retries(self):
        wire = steps.SHARD + b"\x19\0\0abc" + pack("<I", Reference.checksum(b"abc", 3))
        for mode in ("split", "flipped"):
            stats = Counter()
            request, answer = steps.session(Reference, wire, b"abc", [(12, 3)], mode, stats)
            op, calls, size = unpack_from("<BII", request)
            self.assertEqual((op, calls, size), (6, stats["calls"], len(request) - 9))
            rows = []
            p, q = 9, 0
            for _ in range(calls):
                n, limit = unpack_from("<II", request, p)
                p += 8 + n
                used, wrote, done, pos, blocks, _, _, have, seen, active, actual = unpack_from(steps.STEP, answer, q)
                q += calcsize(steps.STEP)
                self.assertLessEqual(wrote, limit)
                if wrote:
                    self.assertEqual(answer[q:q + wrote], b"abc")
                    self.assertFalse(done)
                q += wrote
                if used > n:
                    self.assertEqual((used, wrote, done, pos, blocks, have), (4, 0, 0, 12, 1, 0))
                    rows.append(n)
            self.assertEqual((p, q, rows), (len(request), len(answer), [0, 1, 2, 3]))
            self.assertEqual((done, have, active, pos), (1, 1, 1, len(wire)))
            self.assertEqual(actual, 0xAD770999)
            self.assertEqual(actual ^ seen, 0x80000000 if mode == "flipped" else 0)
            self.assertEqual(stats["trailer_only"], 5)
            self.assertEqual(stats["pre_trailer_output"], 1)

    def test_complete(self):
        items = [("wide", 8, 3, b"example", b"x"), ("short", 7, 2, b"cut", None)]
        state = pack(steps.STATE, 1, 7, 1, 0, 0, 1, 42, 1, 42)
        record = pack("<BIQ", 0, 8, 1) + state
        buf = b"\xa7x\xa7\xa7\xa7"
        end = b"\0\xa7yz\xa7"
        raw = record + buf + end
        self.assertEqual(steps.inspect_complete(items, raw), {"accepted": 1, "rejected": 1, "mismatched_sum": 0})
        for bad in [raw[:-1], raw + b"!", raw.replace(b"x", b"z"), raw.replace(b"\xa7", b"\x00"),
                    record + buf + b"\1" + end[1:], record[:-1] + b"\2" + buf + end]:
            with self.assertRaises(ValueError):
                steps.inspect_complete(items, bad)

    def test_interop(self):
        call = b"D" + pack("<Q", 4) + b"data" + pack("<Q", 2) + b"ok"
        self.assertEqual(tests.records(call * 2, "DD"), sha256(call * 2).hexdigest())
        for bad in (b"", b"D", call[:7], call[:-1], call + b"x", b"E" + call[1:]):
            with self.assertRaises(ValueError):
                tests.records(bad, "D")
        self.assertEqual(Counter("".join(tests.TESTS.values())), {"E": 2, "D": 208})

    def test_methods(self):
        lines = [f"{i:x} ruzstd::test::{i}" + (" panics " if i < 4 else "") for i in range(62)]
        self.assertEqual(tests.methods("\n".join(lines))["test::2"], ("2", True))
        for bad in (lines[:-1], lines + lines[:1], lines + ["a ruzstd::extra"],
                    ["abc ruzstd::none", *lines[1:]], [*lines[:-1], "a ruzstd::extra"]):
            with self.assertRaises(ValueError):
                tests.methods("\n".join(bad))


if __name__ == "__main__":
    unittest.main()
