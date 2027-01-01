from collections import Counter
from dataclasses import replace
import unittest
import zlib

import adler_assembly
import inflate_trailer_cases as c
import inflate_trailer_trace as trace


def records(item):
    data = c.expected(item, Counter())
    pos = 0
    for _, _, cap in (*item.before(), *item.schedule):
        rc, used, length, n = c.RESULT.unpack_from(data, pos)
        pos += c.RESULT.size
        msg = data[pos:pos+n]
        pos += n
        state = c.STATE.unpack_from(data, pos)
        pos += c.STATE.size
        history = data[pos:pos + state[17]]
        pos += state[17]
        output = data[pos:pos + cap + 2]
        pos += cap + 2
        yield (rc, used, length, msg), state, history, output
    if pos != len(data):
        raise ValueError("wrong result size")


class TrailerTests(unittest.TestCase):
    def test_partial_check_visible_and_private_digests(self):
        data = b"abc"
        check = zlib.adler32(data)
        for cut in range(4):
            item = c.session(data, 15, 0, cut, 4, trailing=b"extra")
            (a, s, history, out), (b, t, more, _), (d, _, _, _) = records(item)
            self.assertEqual(a, (-5, item.start + cut, 3, b""))
            self.assertEqual(s[:6], (c.CHECK, 8 * cut, 5, 0, 0, int.from_bytes(check.to_bytes(4)[:cut], "little")))
            self.assertEqual(s[12:16], (6, 1, check, 64 + 8 * cut))
            self.assertEqual(history, data)
            self.assertEqual(out, c.GUARD + data + c.GUARD * 4)
            self.assertEqual(b, (1, item.start + 4, 3, b""))
            self.assertEqual((t[0], t[5], t[9], t[13:16], more, d), (c.DONE, 0, 5, (check, check, 64), data, b))

    def test_complete_check_never_appends_to_history(self):
        for bit in (None, 0, 31):
            item = c.session(b"abc", 15, 1, 4, 4, bit, trailing=b"extra")
            (a, s, history, _), (b, _, _, _), (d, _, _, _) = records(item)
            self.assertEqual(history, b"")
            self.assertEqual(s[12], 3)
            self.assertEqual((a, b), (d, d))
            self.assertEqual(a[1:3], (item.start + 4, 3))
            self.assertEqual((a[0], a[3], s[0], s[1]), (1, b"", c.DONE, 0) if bit is None
                             else (-3, c.BAD_SUM, c.BAD, 32))

    def test_truncation_and_no_progress(self):
        item = c.session(b"x", 15, 1, 1, 0, final=1)
        self.assertEqual([reply[0] for reply, *_ in records(item)], [0, -5, -5])
        counts = Counter()
        c.expected(item, counts)
        self.assertEqual((counts["truncated"], counts["no_progress"]), (1, 2))
        with self.assertRaises(ValueError):
            c.expected(replace(item, schedule=((0, item.start - 1, 3),)), Counter())
        with self.assertRaises(ValueError):
            c.session(b"x", 15, 1, 2, 4, final=1)

    def test_bad_gzip_crc_stops_before_length(self):
        for bit in range(64):
            item = c.session(b"abc", 31, 6, 6, 0, bit)
            (_, s, *_), (b, t, *_), (d, _, _, _) = records(item)
            self.assertEqual(s[0], c.BAD if bit < 32 else c.LENGTH)
            self.assertEqual(b, (-3, item.start + (4 if bit < 32 else 8), 3, c.BAD_SUM if bit < 32 else c.BAD_SIZE))
            self.assertEqual((d, t[0], t[1]), (b, c.BAD, 32))
            with self.assertRaises(ValueError):
                c.divided(item, b"", Counter())

    def test_resumption_wrap_and_dropped_history(self):
        w = c.Prefix(5)
        for chunk, expected in [(b"ab", b"ab"), (b"cde", b"abcde"), (b"fg", b"fgcde"),
                                (b"hijk", b"kghij"), (b"0123456", b"23456")]:
            w.add(chunk)
            self.assertEqual(w.physical(), expected)
        item = next(q for q in c.resumed() if len(q.history) == 2)
        (first, second, a, b, _) = records(item)
        self.assertEqual((first[1][0], second[1][0]), (c.TYPE_DO, c.TYPE_DO))
        self.assertEqual(a[1][13], zlib.adler32(b"".join(item.history)))
        self.assertEqual(b[1][13], zlib.adler32(b"".join(item.history) + item.data))
        self.assertEqual(b[1][7], sum(map(len, item.history)) + len(item.data))

    def test_avx2_call_oracle(self):
        item = c.session(b"x" * 11000, 12, 6, 1, 0)
        events = []
        self.assertEqual(list(trace.calls([item], True)), [(1, 6904), (zlib.adler32(b"x" * 6904), 4096)])
        for seed, n in trace.calls([item], True):
            events += [f"adler {seed} {n} 21"]
            events += [f"stripes {k}" for k in adler_assembly.groups(n, 21)]
        trace.validate([item], events, True)
        for changed in (events[:-1], events + events[:1], [events[0].replace("1 ", "2 ", 1)] + events[1:]):
            with self.assertRaises(ValueError):
                trace.validate([item], changed, True)
        # The same data with all four trailer bytes ready is a single fold.
        ready = c.session(item.data, 12, 6, 4, 0)
        self.assertEqual(list(trace.calls([ready], False)), [(1, len(item.data))])
        self.assertEqual(list(trace.calls([ready], True)), [])


if __name__ == "__main__":
    unittest.main()
