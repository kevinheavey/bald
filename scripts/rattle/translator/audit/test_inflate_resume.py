"""Check the exact boundary between two invocations of dispatch."""
from dataclasses import replace
from struct import unpack_from
import unittest

from deflate_wire import DIST, FIXED
import inflate_payload_cases as raw
import inflate_resume_sessions as cases
from inflate_payload_inputs import token


def inspect(session, l=(), d=()):
    _, data, counts = cases.group(l, d, [session])
    rows = []
    for _, room in session.calls:
        fields = unpack_from("<BBB6IBQI", data)
        rows.append((fields, data[40:40 + room]))
        data = data[40 + room:]
    if data:
        raise ValueError("unexpected trailing result")
    return rows, counts


class Resume(unittest.TestCase):
    def test_before_and_after_fast_entry(self):
        w = token(FIXED, DIST, (4,), 285, 0, 0, 0)
        w.symbol(FIXED, 5).symbol(FIXED, 256)
        for left in (1, 2):
            for available in (14, 15):
                for remaining in (259, 260):
                    fast = int(available == 15 and remaining == 260)
                    calls = ((3, 259 - left), (3 + available, left + remaining))
                    rows, counts = inspect(cases.Session(w.case(0, 18), calls))
                    (first, _), (second, body) = rows
                    self.assertEqual(first[:8], (raw.MATCH, raw.PAUSE, 0, left, 1, 258, 0, 13))
                    # A fast terminal retains the previous slow back counter.
                    self.assertEqual(second[:8], (raw.TYPE, raw.PAUSE, 0, 0, 1, 258, 0, 13 if fast else 0xffffffff))
                    self.assertEqual(body[:second[-1]], bytes([4]) * left + bytes([5]))
                    self.assertEqual(second[8:], (2, 4, 14, left + 1))
                    self.assertEqual((counts["fast"], counts["fast_after_write"]), (fast, fast))

    def test_one_byte_at_a_time(self):
        w = token(FIXED, DIST, (), 284, 31, 29, 8191)
        w.symbol(FIXED, 256)
        session = cases.Session(w.case(0, 7), tuple((n, 20) for n in range(1, 5)))
        rows, _ = inspect(session)
        self.assertEqual([f[:8] for f, _ in rows], [
            (raw.LEN_EXT, raw.PAUSE, 0, 227, 0, 0, 5, 8),
            (raw.DISTANCE, raw.PAUSE, 0, 258, 0, 258, 5, 13),
            (raw.DIST_EXT, raw.PAUSE, 0, 258, 24577, 258, 13, 18),
            (raw.BAD, raw.ERROR, raw.TOO_FAR, 258, 32768, 258, 13, 31),
        ])
        self.assertEqual([f[8:] for f, _ in rows], [(1, 0, 0, 0), (1, 3, 7, 0), (1, 6, 63, 0), (1, 1, 0, 0)])
        for _, body in rows:
            self.assertEqual(body, bytes([0x9d]) * 20)

    def test_repeated_full_writer_delays_distance_error(self):
        w = token(FIXED, DIST, (), 257, 0, 0, 0)
        w.symbol(FIXED, 256)
        rows, _ = inspect(cases.Session(w.case(0, 16), ((2, 0), (2, 0), (16, 1))))
        first, second, last = [t for t, _ in rows]
        self.assertEqual(first[:3], (raw.MATCH, raw.PAUSE, 0))
        self.assertEqual(first[:8], second[:8])
        self.assertEqual(second[8:], (0, 4, 0, 0))
        self.assertEqual(last[:3], (raw.BAD, raw.ERROR, raw.TOO_FAR))
        self.assertEqual(second[3:], last[3:])

    def test_reserved_distance_retains_length_suffix_width(self):
        w = token(FIXED, DIST, (), 284, 31, 30, 0)
        rows, _ = inspect(cases.Session(w.case(0, 3), ((1, 10), (2, 12), (3, 260))))
        fields, body = rows[-1]
        self.assertEqual(fields[:8], (raw.BAD, raw.ERROR, raw.DISTANCE_CODE, 258, 0, 258, 5, 18))
        self.assertEqual(fields[-1], 0)
        self.assertEqual(body, bytes([0x9d]) * 260)

    def test_incomplete_length_at_fast_entry(self):
        for n, session in enumerate(cases.wide_prefixes()):
            rows, counts = inspect(session, cases.DEEP_LIT, cases.DEEP_DIST)
            first, _ = rows[0]
            second, body = rows[1]
            self.assertEqual(first[:3], (raw.LEN, raw.PAUSE, 0))
            self.assertEqual(first[8:10], (1, n + 8))
            self.assertEqual(body[:258], b"x" * 258)
            self.assertEqual(second[-1], 258)
            self.assertEqual(counts["fast_wide"], 1)

    def test_refill_counts(self):
        _, _, counts = cases.group(cases.DEEP_LIT, cases.DEEP_DIST, cases.refills())
        self.assertEqual((counts["sessions"], counts["fast"], counts["rounds"], counts["refill"]),
                         (64, 64, 96, 32))

    def test_window_rotation(self):
        a = raw.HISTORY[:256]
        job = raw.Case(0, 0, b"", 0, size=256)
        for n in (255, 256, 257):
            history = cases.extend_history(b"abc", 256, a + b"d" if n == 257 else a[:n])
            next_pos, have, area = replace(job, history=history).window()
            self.assertEqual(have, 256)
            self.assertEqual(next_pos, 2 if n < 256 else 0)
            self.assertEqual(area[next_pos:256] + area[:next_pos], history[-256:])

    def test_long_blocks(self):
        session = list(cases.long_history())[-2]
        result, counts = inspect(session)
        self.assertEqual([f[0] for f, _ in result], [raw.MATCH, raw.MATCH, raw.TYPE])
        self.assertEqual([f[-1] for f, _ in result], [262144, 262144, 4096])
        self.assertEqual([f[3] for f, _ in result], [242, 226, 0])
        self.assertEqual(counts["fast_after_write"], 2)
        data = b"".join(buf[:f[-1]] for f, buf in result)
        history = session.original.history
        expected = bytearray(history[-32768:])
        for _ in range(512):
            for distance in (32768, 1, 11, 32768):
                period = expected[-distance:]
                expected.extend((period * (258 // distance + 1))[:258])
        self.assertEqual(data, expected[32768:])

    def test_source_cannot_be_retracted_or_restarted_after_end(self):
        w = cases.Wire().symbol(FIXED, 256)
        session = cases.Session(w.case(0, 16), ((1, 1), (16, 1)))
        paused = cases.Wire().symbol(FIXED, 65).symbol(FIXED, 256)
        with self.assertRaisesRegex(ValueError, "invalid transition"):
            inspect(cases.Session(paused.case(0, 16), ((2, 0), (1, 1))))
        with self.assertRaises(ValueError):
            inspect(session)
        with self.assertRaises(ValueError):
            inspect(replace(session, calls=((0, 1), (17, 1))))
        with self.assertRaises(ValueError):
            inspect(replace(session, original=replace(session.original, initial=8)))


if __name__ == "__main__":
    unittest.main()
