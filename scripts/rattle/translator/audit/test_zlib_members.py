"""Keep BFD decisions, input slices and the independent miniz replay distinct."""
from collections import Counter
from dataclasses import replace
from struct import pack
import unittest
import zlib

from codec_proof import extract
from section_source import once
from shard_cases import Case, HEADER, LITERAL
import shard_pool_source
import zlib_member_cases as cases
import zlib_member_source as source
from zlib_members import MUTATIONS


def call(kind, status, wire, used, made, out, message=None):
    n = 0 if message is None else 1 + len(message)
    return cases.EVENT.pack(kind, status, len(wire), len(out), used, made, 0, n) + (message or b"") + out


class Members(unittest.TestCase):
    def test_emitted(self):
        body = source.library()
        driver = source.driver()
        self.assertIn("stream = &stream[consumed..];", body)
        self.assertIn("saturating_mul(1032).saturating_add(64)", body)
        self.assertIn("status != DONE || consumed == 0", body)
        self.assertIn("TINFL_FLAG_PARSE_ZLIB_HEADER | inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF", driver)
        self.assertNotIn("zlib_rs::", driver)
        for _, old, new, _ in MUTATIONS:
            self.assertNotEqual(body, once(body, old, new))

    def test_log_is_a_separate_call(self):
        for program in shard_pool_source.sources():
            logged = source.observe(program)
            for name in ("inflate_zlib", "zlib_member", "fast_zlib_member", "native_zlib"):
                body = extract(source.decoder(), name).removeprefix("pub ")
                self.assertEqual(logged.count(body), 1)
            self.assertEqual(logged.count("3 => answer(inflate_zlib(size, wire)),"), 1)
            self.assertEqual(logged.count("32 => observed_bfd(size, wire),"), 1)

    def test_threshold_and_counts(self):
        bad = (5, 1, 1)
        m = (4, 6, 4095)
        z = (2, 7, 4096)
        skip = cases.SKIP
        self.assertEqual(cases.simulate(4095, 12, 4095, [(skip, m)]), (0, 6, 4095, 1))
        self.assertEqual(cases.simulate(4096, 12, 4096, [(skip, m)]), (0, 0, 4096, 0))
        self.assertEqual(cases.simulate(4096, 12, 4095, [(z, skip)]), (0, 7, 4096, 1))
        self.assertEqual(cases.simulate(4096, 12, 4095, [(z, m)]), (4, 0, 0, 1))
        self.assertEqual(cases.simulate(4096, 12, None, [(bad, m), (skip, (4, 6, 1))]), (0, 12, 4096, 2))
        self.assertEqual(cases.simulate(4096, 12, None, [(bad, m), (skip, (4, 6, 0))]), (3, 12, 4095, 2))
        self.assertEqual(cases.simulate(4096, 12, None, [((2, 0, 4096), (4, 0, 4096))]), (2, 0, 0, 1))

    def test_trailer_and_stale_writes(self):
        plain = b"Q" * 4096
        corrupt = cases.flip(zlib.compress(plain))
        c = Case("bad", 3, 1, 4096, corrupt, code=LITERAL, message=cases.BAD)
        n = len(corrupt)
        native = call(0, 1, corrupt, 0, 0, b"N" * 4096)
        fast = call(1, 5, corrupt, n, 4096, plain, b"incorrect data check")
        fallback = call(2, 2, corrupt, n, 4096, b"M" * 4096)
        h = HEADER.pack(1, 0, 0) + cases.BAD.encode()
        query, reply, trail, d = cases.checked(c, native + fast + fallback, h, b"")
        self.assertEqual(d, (2, 0, 0, 1))
        self.assertEqual(trail[1].message, b"incorrect data check")
        self.assertNotIn(b"M" * 4096, query)
        self.assertTrue(query.endswith(plain))
        self.assertEqual(reply, trail[-1].pack() + cases.DECISION.pack(*d))
        with self.assertRaises(ValueError):
            cases.checked(c, native + fast, h, b"")

    def test_empty_and_unused_members(self):
        a, b = zlib.compress(b""), zlib.compress(b"b")
        c = Case("stop", 3, 1, 1, a + b + a, b"b")
        h = HEADER.pack(0, 0, 0)
        first = call(2, 4, c.wire, len(a), 0, b"\0")
        second = call(2, 4, b + a, len(b), 1, b"b")
        _, _, _, d = cases.checked(c, first + second, h, b"b")
        self.assertEqual(d, (0, len(a + b), 1, 2))
        for wrong in [first + first, first + second + second, second]:
            with self.assertRaises(ValueError):
                cases.checked(c, wrong, h, b"b")
        with self.assertRaises(ValueError):
            cases.checked(replace(c, wire=a + cases.flip(b) + a), first + second, h, b"b")

    def test_cases(self):
        examples = list(cases.retry_cases()) + list(cases.blocks())
        self.assertEqual(len({c.name for c in examples}), len(examples))
        results = Counter(c.message for c in examples)
        self.assertEqual(results[cases.SHORT], 8)
        self.assertEqual(results[cases.LIMIT], 12)
        self.assertEqual(results[""], 49)
        for c in examples:
            if c.message:
                continue
            wire = c.wire
            data = bytearray()
            while wire:
                obj = zlib.decompressobj()
                data.extend(obj.decompress(wire))
                self.assertTrue(obj.eof)
                if len(data) == c.size:
                    break
                wire = obj.unused_data
            self.assertEqual(bytes(data), c.plain)
