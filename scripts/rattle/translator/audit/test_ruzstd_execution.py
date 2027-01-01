"""The same repeat code has a different meaning without literals."""
from collections import Counter
from dataclasses import replace
import unittest

import ruzstd_execution_cases as cases


class ExecutionTests(unittest.TestCase):
    def test_offset_history(self):
        prior = (7, 5, 3)
        for ll, expected in [
                (0, [(5, 7, 3), (3, 7, 5), (6, 7, 5), (1, 7, 5)]),
                (1, [prior, (5, 7, 3), (3, 7, 5), (1, 7, 5)])]:
            for code, result in enumerate(expected, start=1):
                self.assertEqual(cases.change(prior, ll, code), result)
        self.assertEqual(cases.change(cases.OFFSETS, 0, 3), (0, 1, 4))
        for offsets, code in [(prior, 0), (prior, 1 << 32), ((0, 1, 4), 3)]:
            with self.assertRaises(ValueError):
                cases.change(offsets, 0, code)

    def test_retain_literals_and_history(self):
        example = cases.example("wrap", ((b"abc", [(2, 5, 4), (2, 3, 2)]),), used=0, head=11, extra=1, count=0)
        history = cases.History(example, Counter())
        message, debug = history.block(*example.steps[0])
        self.assertEqual(message, "Sequence wants to copy up to byte 4. Bytes in literalsbuffer: 3")
        self.assertEqual(debug, "NotEnoughBytesForSequence { wanted: 4, have: 3 }")
        self.assertEqual(history.offsets, (1, 1, 4))
        self.assertEqual(history.live, b"abbbbbb")
        self.assertEqual((history.tail(), history.counter), (6, 7))
        self.assertEqual(history.data[:6], b"bbbbbb")

    def test_window_expires_at_next_byte(self):
        example = cases.example("dict", ((b"k", [(1, 4, 23)]),), dictionary=b"abcd", window=16)
        history = cases.History(example, Counter())
        message, _ = history.block(*example.steps[0])
        self.assertEqual(message, "OffsetTooBig { offset: 20, buf_len: 17 }")
        self.assertEqual(history.offsets, (20, 1, 4))
        self.assertEqual(history.live[-1:], b"k")
        for length, counter, output in [(2, 17, b"bc"), (3, 17, b"bcd"), (4, 21, b"bcd\x11")]:
            history = cases.History(replace(example, window=17), Counter())
            self.assertEqual(history.block(b"k", [(1, length, 23)]), ("", ""))
            self.assertEqual(history.counter, counter)
            self.assertEqual(history.live[17:], output)

    def test_execution_guards(self):
        example = cases.example("bounded", ((b"xy", []),), extra=1)
        history = cases.History(example, Counter())
        with self.assertRaises(ValueError):
            history.block(b"xyz", [])
        with self.assertRaises(ValueError):
            history.block(b"", [(0, 1 << 32, 1)])
        history = cases.History(replace(example, count=(1 << 64) - 2), Counter())
        with self.assertRaises(ValueError):
            history.block(b"xy", [])
