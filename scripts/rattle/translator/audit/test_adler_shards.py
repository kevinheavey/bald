"""Review the fold projection, oracle and negative cases without a compiler."""
import unittest
import zlib

import adler_shard_cases as cases
import adler_shards_source as source
from shard_cases import SHARD


class ShardChecks(unittest.TestCase):
    def test_projection(self):
        definition, decision = source.original()
        strict = source.functions(True)
        control = source.functions(False)
        self.assertIn(definition, strict)
        self.assertEqual(control.count(decision), 1)
        self.assertEqual(strict.count(decision.replace(source.COMBINE, "adler32_combine")), 1)
        self.assertEqual(strict.count("#[total]"), 2)
        self.assertIn(source.KERNEL + "(1, chunk)", strict)
        self.assertIn(source.PUBLIC + "(1, chunk)", control)
        for s in ["ensures", "#[total]", source.KERNEL, "SHARD_DECISION"]:
            self.assertNotIn(s, control)

    def test_zip(self):
        self.assertEqual(SHARD, 256 * 1024)
        parts = [b"x" * SHARD, bytes(SHARD), b"y"]
        words = list(map(zlib.adler32, parts))
        n = 2 * SHARD + 1
        all_bytes = zlib.adler32(b"".join(parts))
        self.assertEqual(cases.joined(words, n), all_bytes)
        self.assertEqual(cases.joined(words + [123], n), all_bytes)
        prefix = zlib.adler32(parts[0] + parts[1])
        self.assertEqual(cases.joined(words, n - 1), prefix)
        self.assertEqual(cases.joined(words[:2], n), prefix)
        self.assertEqual(cases.joined([], n), 1)
        self.assertNotEqual(cases.joined(words[::-1], n), all_bytes)
        for word in (65521, 65521 << 16, -1, 1 << 32):
            with self.assertRaises(ValueError):
                cases.joined([word], n)

    def test_decisions(self):
        raw = bytes(SHARD + 1)
        check = zlib.adler32(raw)
        rows = list(cases.variants(raw))
        self.assertEqual(rows[0], (cases.KERNEL, check, None, True))
        self.assertIn((cases.FAILED, check, None, False), rows)
        for bit in range(32):
            self.assertIn((cases.KERNEL, check ^ (1 << bit), None, False), rows)
        _, expected, info = cases.data([b"", raw])
        self.assertEqual(info["counts"]["failed"], 2)
        self.assertEqual(info["counts"]["packed"], 66)
        self.assertEqual(info["counts"]["accepted"], sum(expected))
        cases.validate(expected, expected)
        for bad in [expected[1:], expected + b"\0", bytes(len(expected)), b"\x02" + expected[1:]]:
            with self.assertRaises(ValueError):
                cases.validate(bad, expected)
        with self.assertRaises(ValueError):
            cases.data([])


if __name__ == "__main__":
    unittest.main()
