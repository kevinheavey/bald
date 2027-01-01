"""Keep the exact marker rule and its two edge conditions independently testable."""
from collections import Counter
from dataclasses import replace
from struct import pack
import unittest

from codec_proof import extract
from deflate_cases import exact
from section_source import once
from shard_cases import Case, MARKER, MINIMUM, SHARD
import shard_pool_source
from zlib_split import MUTATIONS
import zlib_split_cases as cases
import zlib_split_source as source


class Marker(unittest.TestCase):
    def test_emitted(self):
        lib = source.library()
        self.assertEqual(lib.count("claimed(&raw[..raw.len().min(2 * SHARD)], marker, pieces.len())? + 4"), 1)
        self.assertNotIn("memchr", lib)
        self.assertIn('stream.strip_prefix(b"\\x78\\x01")?.split_last_chunk::<4>()?', lib)
        self.assertIn("size <= compressed.saturating_mul(8)", lib)
        self.assertIn("if raw.len() > 2 * SHARD", lib)
        for file, old, new, _ in MUTATIONS:
            body = lib if file.startswith("zparts/") else (source.CASE / "member/lib.rt").read_text()
            self.assertNotEqual(body, once(body, old, new))

    def test_observation(self):
        original = extract(source.decoder(), "sharded_zlib").removeprefix("pub ")
        for program in shard_pool_source.sources():
            observed = source.observe(program)
            self.assertEqual(observed.count(original), 1)
            self.assertEqual(observed.count(source.FIND), 2)
            self.assertEqual(observed.count("6 => optional(sharded_zlib(par, size, wire))"), 1)
            self.assertEqual(observed.count("31 => optional(observe(size, wire))"), 1)
            with self.assertRaises(ValueError):
                source.observe(program.replace(source.FIND, "None"))
            with self.assertRaises(ValueError):
                source.observe(program + original)

    def test_first(self):
        data = b"abc" + MARKER + MARKER + b"x"
        yes = [data[:7], data[7:]]
        self.assertEqual(cases.split(SHARD + 1, data, [3]), yes)
        self.assertEqual(cases.split(SHARD + 1, data, [3, 99]), yes)
        for offsets in ([], [0], [7], [4], [2], [0xffffffff]):
            self.assertIsNone(cases.split(SHARD + 1, data, offsets))
        self.assertEqual(cases.split(SHARD + 1, data[:7], [3]), [data[:7], b""])
        self.assertEqual(cases.layout(yes), b"\1" + pack("<II", 2, 7) + data[:7] + pack("<I", 5) + data[7:])

    def test_positions_and_plan(self):
        n = MINIMUM // SHARD - 1
        part = b"X" * (cases.WINDOW - 4) + MARKER
        raw = MARKER * (n - 1) + part + b"Y" * cases.WINDOW
        wire = cases.HEADER + raw + b"abcd"
        c = Case("probe", 6, 1, MINIMUM, wire, code=cases.DECLINED)
        positions = [0] * (n - 1) + [cases.WINDOW - 4]
        recorded = cases.observations(c).plain
        self.assertEqual(recorded, cases.words(positions))
        _, layout, pieces = cases.member(c, recorded)
        self.assertEqual(b"".join(pieces), raw)
        self.assertEqual(layout, cases.layout(pieces) + b"abcd")
        for bad in (recorded[:-4], recorded + bytes(4), cases.words(positions[::-1])):
            with self.assertRaises(ValueError):
                cases.member(c, bad)
        # One more byte before the marker is a search miss. One extra
        # trailing byte retains the evidence but disqualifies the tail.
        late = replace(c, wire=wire.replace(part, b"Y" + part))
        long = replace(c, wire=wire + b"x")
        self.assertEqual(cases.observations(late).plain, recorded[:-4])
        self.assertEqual(cases.observations(long).plain, recorded)
        for case in (late, long):
            self.assertIsNone(cases.member(case, cases.observations(case).plain)[2])
        for case in (replace(c, threads=3), replace(c, size=MINIMUM - 1), replace(c, wire=wire[1:]),
                     replace(c, wire=wire[:MINIMUM // 8 - 1])):
            self.assertEqual(cases.observations(case).code, cases.DECLINED)

    def test_padding(self):
        plain = b"abcd" * 32
        for i in range(5):
            length = len(plain) + 20 + i
            for last in (False, True):
                raw = cases.padded(plain, length, last)
                self.assertEqual(len(raw), length)
                self.assertEqual(exact(raw if last else raw + b"\x03\0", -15), plain)
                self.assertEqual(raw.find(MARKER), -1 if last else length - 4)
        for bad in (0, len(plain) + 4, 1 << 20):
            with self.assertRaises(ValueError):
                cases.padded(plain, bad, True)

    def test_adversarial(self):
        self.assertEqual(Counter(kind for _, _, kind in cases.partitions()),
                         dict(gate=60, forged=48, limit=3, tiny=180))
        self.assertEqual(Counter(kind for _, _, kind in cases.proposals()), dict(claim=7425, large=12))


if __name__ == "__main__":
    unittest.main()
