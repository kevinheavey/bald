"""Can the search audit distinguish incorrect choices at the same byte?"""
from collections import Counter
from unittest import TestCase
from unittest.mock import patch
from types import SimpleNamespace

import aho_cases as cases
import aho_release as release
import cpu


class SearchReference(TestCase):
    def test_end_then_start_and_insertion_order(self):
        patterns = [b"b", b"abcd", b"ab", b"ab", b"AB"]
        hits = cases.hits(patterns, b"abcdab", False)
        self.assertEqual(list(cases.select(hits, 0)), [(2, 0, 2), (2, 4, 6)])
        self.assertEqual(list(cases.select(hits, 1)), [(1, 0, 4), (2, 4, 6)])
        self.assertEqual(sorted(hits, key=lambda h: cases.order(h, 0))[:3], [(2, 0, 2), (3, 0, 2), (0, 1, 2)])
        hits = cases.hits([b"ab", b"abc", b"c"], b"AbC", True)
        self.assertEqual(list(cases.select(hits, 1)), [(0, 0, 2), (2, 2, 3)])
        self.assertEqual(list(cases.select(hits, 2)), [(1, 0, 3)])

    def test_binary_offsets_and_trailing_bytes(self):
        hits = cases.hits([b"\xff", b"\0a"], b"\xfe\xff\0A!", True)
        self.assertEqual(hits, [(0, 1, 2), (1, 2, 4)])
        self.assertEqual(cases.replace(b"\xfe\xff\0A!", hits), b"\xfe\x00\x01!")
        self.assertEqual(cases.replace(b"...", [(257, 1, 2)]), b".\x01.")

    def test_validate_the_whole_transcript(self):
        output = b"find 4 0 1\nreplace 4\n"
        lines = output.splitlines()
        cases.validate(output, lines)
        for altered in (output[:-1], output + b"\n", output + output, output[2:], output.replace(b"0", b"1")):
            with self.assertRaises(ValueError):
                cases.validate(altered, lines)
        totals = Counter(line.split(b" ", 1)[0].decode() for line in cases.expected())
        self.assertEqual(totals, release.CASES)

    def test_unexplained_proof_failure_cannot_count_as_the_cpu_boundary(self):
        for code, message in [(0, ""), (1, "error: something else"), (1, "no response")]:
            result = SimpleNamespace(returncode=code, stderr=message)
            with patch.object(cpu, "bazel", return_value=result), self.assertRaises(RuntimeError):
                release.proof("//example")
