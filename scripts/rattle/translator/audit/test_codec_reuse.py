from dataclasses import replace
from random import Random
import unittest

import codec_cache_cases as cache
import codec_reuse_cases as cases
import codec_reuse_source as source
import codec_reuse_trace as trace


class ReferenceEncodingTests(unittest.TestCase):
    def test_search_boundary_and_contiguous_extension(self):
        src = Random(2).randbytes(4096)
        prefix = b"p"*64
        frame = prefix + src
        expected = cache.record(len(frame), cache.literal(prefix) + cache.ref(0, len(src)))
        self.assertEqual(cases.packed(src, frame), expected)
        self.assertFalse(cases.packed(src, b"p" + frame))
        self.assertFalse(cases.packed(src[:-1], src))

    def test_first_needle_only_and_consecutive_misses(self):
        src = Random(3).randbytes(8192)
        # The second match would reproduce the whole first chunk.
        frame = src[:16] + bytes([src[16] ^ 1]) + src
        stored = cases.packed(src, frame)
        self.assertEqual(stored, cache.record(len(frame), cache.literal(frame[:1041]) + cache.ref(1024, 7168)))
        self.assertFalse(cases.packed(src, frame[:1041] + bytes(1024) + frame[2065:]))
        gaps = bytes(1024) + src[1024:2048] + bytes(1024) + src[3072:]
        self.assertEqual(cache.decode(src, cases.packed(src, gaps), 1).made, gaps)

    def test_precedence_and_limits(self):
        src = b"x"*8192
        ids = bytes(16), bytes([1])*16
        ref = cache.record(5, cache.ref(0, 5))
        direct = b"abcde"
        result = cases.Result(b"", ids, (direct, b""))
        job = cases.Job("first", src, 1, rows=((0, direct), (1, ref)))
        self.assertEqual(trace.expected(job, result), {"zlib": 1, "publish": 1})
        valid = replace(result, records=(b"", ref))
        for rejected in (direct[:-1], bytes(len(src)*2+4097)):
            replay = replace(job, rows=((0, rejected), (1, ref)))
            self.assertEqual(trace.expected(replay, valid), {"zlib": 1, "publish": 1, "unpack": 1})
        # A truncated range forces a complete rebuild and repack.
        replay = replace(job, rows=((1, ref[:-1]),))
        calls = trace.expected(replay, result)
        self.assertEqual(calls["pack"], 1)
        self.assertEqual(calls["deflate"], 1)
        self.assertEqual(calls["buffer"], 1)

    def test_same_cold_and_warm_functions(self):
        original, guest = source.sources()
        self.assertIn("Cache::new(read, false, kind, true)", original)
        self.assertIn("seed.save_current();", original)
        self.assertNotIn("open_for_output", guest)
        for body in (original, guest):
            self.assertIn("store::pack(source, bytes)", body)
            self.assertIn("Par::install(&pool", body)
        self.assertEqual(guest.count("Self::piece::<5>"), 1)
        self.assertEqual(guest.count("Self::piece::<1>"), 2)
        self.assertIn("let checksum = Le::get_at::<u32>", guest)
        self.assertIn("super::store::unpack(source, &hit.bytes, MINIMUM)", guest)
        self.assertIn("hit.accept();", guest)
