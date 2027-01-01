"""Guard the LLD replay boundary, including exact cursor and growth observations."""
from collections import Counter
from struct import pack
import unittest
import zlib

from section_source import once
from shard_cases import HEADER, OWNED
import shard_pool_source
from zlib_lld import DISPATCH, MUTATIONS
import zlib_lld_cases as cases
import zlib_lld_source as source
import zlib_lld_trace as trace
import zlib_member_cases as bfd


def event(kind, status, wire, used, made, output):
    return bfd.EVENT.pack(kind, status, len(wire), len(output), used, made, 0, 0) + output


class Lld(unittest.TestCase):
    def test_dispatch_and_observation(self):
        body = source.library()
        self.assertIn("FAST_ZLIB_MIN..=compressed.saturating_mul(8)", body)
        self.assertIn("miniz_oxide::inflate::decompress_to_vec_zlib_with_limit(stream, size as usize)", body)
        for file, old, new, _ in MUTATIONS:
            if file == DISPATCH:
                self.assertNotEqual(body, once(body, old, new))
        original, _ = source.selection()
        for program in shard_pool_source.sources():
            observed = source.observe(program)
            self.assertEqual(observed.count(original), 1)
            self.assertEqual(observed.count("fn observe_lld("), 1)
            self.assertIn("2 => answer(inflate(c.codec, size, wire)),", observed)

    def test_gate_and_order(self):
        route = cases.route
        z = (2, 1, 4096)
        self.assertEqual(route(4095, 512, 4095, z), cases.MINIZ)
        self.assertEqual(route(4096, 511, 4096, z), cases.MINIZ)
        self.assertEqual(route(4096, 512, 4096, z), cases.NATIVE)
        self.assertEqual(route(4096, 512, 4095, z), cases.FAST)
        for failed in [(2, 0, 4096), (1, 1, 4096), (2, 1, 4095), (2, 1, 4097)]:
            self.assertEqual(route(4096, 512, None, failed), cases.MINIZ)
        self.assertEqual(route(1 << 32, 0, None, z), cases.MINIZ)
        self.assertEqual(route((1 << 32) + 1, 1 << 32, (1 << 32) + 1, z), cases.GATE)
        self.assertEqual(Counter(a[0] for _, a in cases.proposals()), {0: 4032, 1: 2520, 2: 270, 3: 17370})

    def test_external_success(self):
        body = b"b" * 4096
        wire = cases.padded(body, 512)
        c = cases.candidate("fast", 4096, wire)
        native = event(bfd.NATIVE, 1, wire, 0, 0, bytes(4096))
        used = len(zlib.compress(body))
        fast = event(bfd.FAST, 2, wire, used, 4096, body)
        header = HEADER.pack(0, 0, 0)
        q, a, _, path, code = cases.checked(c, native + fast, header, body)
        self.assertEqual((path, code), (cases.FAST, 4))
        self.assertTrue(q.endswith(wire + pack("<Q", 4096) + body))
        self.assertTrue(a.endswith(body))
        with self.assertRaises(ValueError):
            cases.checked(c, native + event(bfd.FAST, 2, wire, used + 1, 4096, body), header, body)

    def test_retry_output_and_diagnostic(self):
        body = b"a" * 4096
        wire = cases.padded(body, 512, True)
        c = cases.candidate("retry", 4096, wire)
        failed = event(bfd.NATIVE, 1, wire, 0, 0, body) + event(bfd.FAST, 5, wire, 28, 4096, body)
        final = event(bfd.MINIZ, 2, wire, 0, 4096, body)
        header = HEADER.pack(OWNED, 0, 0) + b"zlib: Adler32 checksum mismatch"
        q, a, _, path, code = cases.checked(c, failed + final, header, b"")
        self.assertEqual((path, code), (cases.MINIZ, 2))
        self.assertTrue(q.endswith(wire + bytes(8)))
        self.assertNotIn(body, q)
        self.assertTrue(a.endswith(body))
        for record, h in [(failed, header), (failed + final, header[:-1]),
                          (failed + event(bfd.MINIZ, 2, wire, 0, 255, body[:255]), header),
                          (failed + final + final, header)]:
            with self.assertRaises(ValueError):
                cases.checked(c, record, h, b"")

    def test_trace(self):
        c = cases.candidate("pad-4096-512-4096-1", 4096, cases.padded(b"a" * 4096, 512, True))
        steps = [(512, 1024, 0), (494, 2048, 1024), (493, 4096, 2048)]
        hits = ["inflate", "native", "fast", "inflate_uninit", "bounded"]
        hits += [f"call {600 - n} {n} {length} {p} 18446744073709551615 5" for n, length, p in steps]
        self.assertEqual(trace.steps(hits, c, [0, 1, 2], False), steps)
        self.assertEqual(trace.steps(["inflate"] + hits[4:], c, [0, 1, 2], True), steps)
        for prefix in ["call 108 493 4096 2048", "call 107 493 4095 2048", "call 107 493 4096 2047"]:
            wrong = [*hits[:-1], prefix + " 18446744073709551615 5"]
            with self.assertRaises(ValueError):
                trace.steps(wrong, c, [0, 1, 2], False)

    def test_samples(self):
        names = [c.name for c in cases.samples()]
        self.assertEqual(len(names), 443)
        self.assertEqual(len(set(names)), len(names))
        self.assertTrue(set(trace.TRACE) <= set(names))
        c = cases.candidate("one", 2, zlib.compress(b"a") + zlib.compress(b"b"))
        self.assertEqual(c.message, "decompressed size 1 does not match header's 2")
