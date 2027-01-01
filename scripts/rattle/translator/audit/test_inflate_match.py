"""Check the indexed and raw wire oracles without a Cargo or Rattle build."""
from struct import pack, unpack_from
import unittest

import inflate_match_cases as c


class Matches(unittest.TestCase):
    def test_recurrence_across_wrap_and_output(self):
        data = bytes(range(256)) * 2 + b"XY"
        case = c.Case(9, data, b"K", 5, 13, 6)
        self.assertEqual(case.expanded(), b"\xfe\xffXYK\xfe\xffXYK\xfe\xffX")
        request = case.indexed()
        self.assertEqual(unpack_from("<7I", request), (512, 2, 512, 1, 6, 5, 13))
        self.assertEqual(request[28:], b"XY" + data[2:512] + bytes(64) + b"K")
        self.assertEqual(case.expected(6), pack("<BII", 1, 7, 7) + b"K\xfe\xffXYK\xfe")

    def test_exact_history_boundary_and_short_output_priority(self):
        for have, wanted in [(0, b"aaaaaaaa"), (2, b"aAAaAAaA"), (511, b"aAAAAAAA")]:
            data = bytes([65]) * have
            case = c.Case(9, data, b"a", have + 1, 7, 0)
            self.assertEqual(case.indexed()[28:], data + bytes(576 - have) + b"a")
            self.assertEqual(case.expected(0), pack("<BII", 1, 7, 1) + b"a")
            self.assertEqual(case.expected(7), pack("<BII", 0, 0, 8) + wanted)
            too_far = c.Case(9, data, b"", have + 1, 7, 0)
            self.assertIsNone(too_far.expanded())
            self.assertEqual(too_far.expected(0), pack("<BII", 1, 7, 0))
            self.assertEqual(too_far.expected(7), pack("<BII", 2, 0, 0))

    def test_code_limits(self):
        for distance, length in ((0, 3), (32769, 258), (1, 2), (6, 259)):
            with self.assertRaises(ValueError):
                c.fixed(distance, length)

    def test_all_code_and_capacity_boundaries(self):
        samples = list(c.samples())
        self.assertEqual(set(s.length for s in samples), set(range(3, 259)))
        self.assertEqual(set(s.room for s in samples), set(range(260)))
        for d in (*c.DISTANCES, 32769):
            self.assertIn(min(d, 32768), {s.distance for s in samples})
            self.assertIn(max(d - 1, 1), {s.distance for s in samples})
        _, _, _, counts = c.data(samples)
        for name in ("too_far", "bad_check", "overlap", "no_room_too_far", "wrapped_copy", "window_then_output"):
            self.assertGreater(counts[name], 20)

    def test_stream_positions_messages_and_retry(self):
        # No stored blocks. A distance of one fails once output has space.
        s = c.Case(9, b"", b"", 1, 3, 0)
        message = c.TOO_FAR
        failure = pack("<BQQB", 3, 4, 0, len(message)) + message + bytes(260)
        short = pack("<BQQB", 1, 4, 0, 0)
        reply = failure + short + failure
        self.assertEqual(c.validate([s], reply), {"error": 2, "short": 1})
        for i in (0, 1, 9, 18, len(failure), len(failure) + len(short)):
            with self.assertRaises(ValueError):
                c.validate([s], reply[:i] + bytes([reply[i] ^ 1]) + reply[i+1:])
        with self.assertRaises(ValueError):
            c.validate([s], reply[:-1])


if __name__ == "__main__":
    unittest.main()
