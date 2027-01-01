"""Check native rejection, progress and event accounting independently of Rattle."""
from collections import Counter
import unittest

from section_source import once
from shard_cases import Case, HEADER, DECLINED
from shard_pool_source import sources
from zstd_native import MUTATIONS
import zstd_native_cases as cases
import zstd_native_source as source
import zstd_native_trace as trace


class Native(unittest.TestCase):
    def test_coverage(self):
        body = source.library()
        for needle in ["if size > 1 << 32", "if len < 4096", "n.saturating_mul(8)", "remaining == 0 && pos == n",
                       "written.max(128 << 10)", "pos == start && made == written"]:
            self.assertIn(needle, body)
        for _, old, new, _ in MUTATIONS:
            self.assertNotEqual(once(body, old, new), body)
        for program in sources():
            observed = source.observe(program)
            for original in source.sources():
                self.assertEqual(observed.count(original), 1)
            self.assertEqual(observed.count("fn observed_stream("), 1)

    def test_limits(self):
        n = cases.START
        self.assertEqual(cases.native(4095, 512), 0)
        self.assertEqual(cases.native(4096, 512), 1)
        self.assertEqual(cases.native(n - 1, 1), 0)
        self.assertEqual(cases.native(n, n // 8 - 1), 2)
        self.assertEqual(cases.native(n, n // 8), 1)
        for length in (n, n + 1, n * 2 + 1, 1 << 32, cases.MAX):
            cap = 0
            while cap < length:
                current = cap
                cap = cases.reserve(length, cap, cap)
                self.assertTrue(current < cap <= length)
                self.assertEqual(cases.reserve(length, current, cap), cap)
            self.assertEqual(cases.reserve(length, cap, cap), length)

    def test_concatenation_and_stall(self):
        walk = cases.walk
        # An intermediate frame has consumed input but produced nothing.
        # The next consumes nothing while draining buffered output.
        first = [(10, 4, 0, 0), (10, 4, 10, 1)]
        self.assertEqual(walk(10, 5, first), (9, 4, 10, 2))
        self.assertEqual(walk(10, 5, first + [(10, 5, 10, 0)]), (0, 5, 10, 3))
        self.assertEqual(walk(10, 5, first + [(10, 4, 10, 1)]), (4, 4, 10, 3))
        self.assertEqual(walk(10, 5, [(10, 5, 9, 0)]), (2, 5, 9, 1))
        self.assertEqual(walk(10, 5, [(10, 5, 10, 2)]), (3, 5, 10, 1))
        self.assertEqual(walk(10, 5, [(11, 0, 0, 0)]), (5, 0, 0, 1))
        for row in [(10, 3, 10, 0), (10, 4, 9, 0), (10, 5, 11, 1), (9, 5, 10, 0)]:
            self.assertEqual(walk(10, 5, first + [row]), (9, 4, 10, 3))
        self.assertEqual(walk(0, 0, [(0, 0, 0, 0)]), (0, 0, 0, 1))

    def test_events(self):
        c = Case("drain", 15, 2, 3, b"prefix", b"abc")
        a = cases.EVENT.pack(1, 1, 3, 3, 0, 2, 0, 1, 0) + b"a"
        b = cases.EVENT.pack(1, 1, 0, 3, 2, 6, 1, 3, 0) + b"bc"
        header = HEADER.pack(0, 0, 0)
        (_, answer), log, route = cases.checked(c, a + b, header, c.plain)
        self.assertEqual(cases.ANSWER.unpack(answer)[4:8], (0, 6, 3, 2))
        self.assertEqual(trace.calls(log, route, 3, 6), [
            "create", "init", "set 100 23", "stream 3 0 6 0", "stream 3 1 6 2", "free",
        ])
        for bad in (a + b[:len(b) - 1], b, b + a, a + b + b):
            with self.assertRaises(ValueError):
                cases.checked(c, bad, header, c.plain)
        failed = cases.EVENT.pack(1, 0, 3, 3, 0, 2, 0, 3, (1 << 64) - 22) + c.plain
        cases.checked(c, failed, HEADER.pack(DECLINED, 0, 0), b"")
        with self.assertRaises(ValueError):
            cases.checked(c, failed, header, c.plain)

    def test_proposals(self):
        plans = Counter()
        codes = Counter()
        for _, a in cases.proposals():
            fields = cases.ANSWER.unpack(a)
            plans[fields[-1]] += 1
            codes[fields[4]] += 1
        self.assertEqual(plans, {4: 15876, 0: 8496, 3: 3458, 1: 1828, 2: 701})
        self.assertEqual(set(codes), {9, 5, 3, 4, 2, 0})
