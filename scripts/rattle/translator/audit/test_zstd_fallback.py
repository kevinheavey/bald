"""Regression checks for bounded retries, retained bytes and per-read evidence."""
from dataclasses import replace
from struct import pack
import unittest

from section_source import once
from shard_cases import HEADER
import shard_pool_source as pool
from zstd_fallback import MUTATIONS
import zstd_fallback_cases as cases
import zstd_fallback_source as source
import zstd_fallback_trace as trace
from zstd_native_cases import skip
import zstd_reader
import zstd_reads as reads
import zstd_replay as replay


class Fallback(unittest.TestCase):
    def test_projection(self):
        code = source.progress()
        self.assertEqual(code.count("#[total]"), 7)
        for _, old, new, _ in MUTATIONS:
            self.assertNotEqual(once(code, old, new), code)
        plain, _ = source.original()
        for control in pool.sources():
            observed = source.observe(control)
            self.assertIn(plain, observed)
            self.assertIn(source.validator(), observed)
            self.assertNotIn("__codec_append", observed)
            guest = zstd_reader.project(observed)
            self.assertEqual(guest.count("__codec_append(dec.take("), 2)
            self.assertIn(source.DIRECT, guest)
            self.assertNotIn(source.READ, guest)
            self.assertIn("dec.take(" + source.LIMIT + ")", guest)
            for changed in (guest, observed.replace("size + 1 - out.len()", "size + 2 - out.len()"),
                            observed + source.READ):
                with self.assertRaises(ValueError):
                    zstd_reader.project(changed)
        for marker in ("progress::space(", "progress::room(", "progress::ceiling(", source.DIRECT,
                       "flow::exact(len, attempt.ok())", "dec.take(limit)", "Watched { decoder: dec"):
            self.assertIn(marker, source.client().decode())

    def test_budget(self):
        for size in (0, 1, 1 << 32):
            for i in range(16):
                body = skip(9, i)
                self.assertEqual(replay.plan(size, size, body), (replay.SKIP, 17))
                self.assertEqual(replay.plan(size, size, body[:-1]), (replay.SHORT, 0))
                self.assertEqual(replay.plan(size, size + 1, body[:-1]), (replay.WRONG, 0))
                self.assertEqual(replay.plan(size, size, body[:7]), (replay.FRAME, 1))
            self.assertEqual(replay.plan(size, 0, b"a"), (replay.FRAME, size + 1))
            self.assertEqual(replay.plan(size, size, b""), (replay.OK, 0))
        for size, pos in ((1 << 32 | 1, 0), (0, 2), (0, -1)):
            with self.assertRaises(ValueError):
                replay.plan(size, 0, b"a", pos)

    def test_completion(self):
        wire = skip(0) + b"xy"
        first = [(5, 8, 0, 8), (6, 9, 2, 3)]
        self.assertEqual(replay.walk(2, wire, first + [(6, 10, 2, 1)]), (0, 10, 2, 3))
        self.assertEqual(replay.walk(2, wire, first + [(6, 10, 3, 1)]), (1, 10, 3, 3))
        self.assertEqual(replay.walk(2, wire, first + [(3, 10, 2, 1)]), (3, 10, 2, 3))
        self.assertEqual(replay.walk(2, wire, first + [(4, 9, 3, 1)]), (4, 9, 3, 3))
        for tail in ([], [(6, 9, 2, 1)], [(3, 10, 3, 1)], [(4, 10, 2, 1)] * 2, [(6, 10, 1, 1)],
                     [(6, 11, 2, 1)], [(6, 10, 4, 1)], [(6, 10, 2, 2)], [(5, 10, 2, 1)]):
            self.assertEqual(replay.walk(2, wire, first + tail)[0], 9)

    def test_reservation(self):
        # The implicit EOF in Take follows the reserve, without another
        # request to the inner decoder. A short read can leave a large
        # initialized region for the next call.
        self.assertEqual(reads.frame(0, 0, 4, 9, [(4, 4, 1)]), (4, 36, 1, False))
        self.assertEqual(reads.frame(0, 0, 4, 9, [(4, 3, 1), (1, 0, 1)]), (3, 35, 1, False))
        self.assertEqual(reads.frame(0, 512, 900, 7, [(512, 128, 1), (384, reads.FAILURE, 0)]),
                         (128, 512, 0, True))
        self.assertEqual(reads.frame(0, 32768, 65537, 30, [(8192, 8192, 2), (16384, 0, 0)]),
                         (8192, 32768, 0, False))
        for calls in ([], [(8192, 0, 1)], [(32, 33, 0)], [(32, 0, 4)], [(32, 32, 1)],
                      [(32, reads.FAILURE, 2), (32, 0, 0)]):
            with self.assertRaises(ValueError):
                reads.frame(0, 0, 20000, 3, calls)

    def test_wire(self):
        case = cases.Sample("tiny", 2, 2, 3, b"abcdefghijk", b"xyz", terminal=0, prefix=b"xyz")
        h = HEADER.pack(0, 0, 0)
        empty = replay.blob(b"")
        raw = empty + empty + pack("<Q", 1) + replay.ROW.pack(6, 11, 3, 4)
        reads_start = raw + reads.CUT.pack(2, 35) + pack("<Q", 2)
        tail = reads.READ.pack(4, 3, 0) + reads.READ.pack(1, 0, 0) + replay.blob(case.plain)
        record = reads_start + tail
        result = replay.checked(case, h, case.plain, record)
        case.retained(result)
        self.assertEqual(trace.commands(case, result), ([], ["path", "stream 11", "read 4", "read 1", "check"]))
        for bad in (reads_start + reads.READ.pack(3, 3, 0) + tail[24:],
                    raw + reads.CUT.pack(1, 35) + pack("<Q", 2) + tail,
                    raw + reads.CUT.pack(2, 36) + pack("<Q", 2) + tail,
                    raw + reads.CUT.pack(2, 35) + pack("<Q", replay.MAX),
                    record + b"a", record[:-1], record[:-1] + b"w"):
            with self.assertRaises(ValueError):
                replay.checked(case, h, case.plain, bad)
        with self.assertRaises(ValueError):
            replace(case, prefix=b"xy").retained(result)

    def test_fixed(self):
        ok = pack("<BQ", 1, 2) + replay.blob(b"") + b"ab0"
        err = pack("<BQ", 0, 0) + replay.blob(b"oops") + b"ab0"
        self.assertEqual(replay.direct(ok, 3), (2, "", b"ab0"))
        self.assertEqual(replay.direct(err, 3), (None, "oops", b"ab0"))
        for bad in (ok[0:1] + pack("<Q", 4) + ok[9:], ok[:-1], ok + b"x", bytes([0]) + ok[1:],
                    bytes([1]) + err[1:], err[0:1] + pack("<Q", 1) + err[9:]):
            with self.assertRaises(ValueError):
                replay.direct(bad, 3)
