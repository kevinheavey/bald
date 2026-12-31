"""Reject traces with the right call count and the wrong ABI."""
import unittest

from gnu_words import trace


def sample():
    rows = ["poll([{fd=-1}, {fd=0, events=POLLIN}, {fd=2147483647, events=POLLIN}], "
            "3, 0) = 2 ([{fd=0, revents=POLLIN|POLLHUP}, {fd=2147483647, revents=POLLNVAL}])",
            "poll(NULL, 0, 0)                   = 0 (Timeout)"]
    for n in [4294967295, 2147483648, 2147483647, 0, 12345]:
        rows.extend([f"futex(0x2000, FUTEX_WAIT_PRIVATE, {4294967295 - n}, NULL) = -1 EAGAIN",
                     f"futex(0x2000, FUTEX_WAIT_PRIVATE, {n}, {{tv_sec=0, tv_nsec=0}}) = -1 ETIMEDOUT",
                     "futex(0x2000, FUTEX_WAKE_PRIVATE, 2147483647) = 0"])
    return rows


class TraceTest(unittest.TestCase):
    def test_five_complete_groups(self):
        rows = sample()
        trace(rows)
        trace(["poll([{fd=0, events=0}, {fd=1, events=0}, {fd=2, events=0}], 3, 0) = 0 (Timeout)", *rows])

    def test_reject_changed_word_or_operand(self):
        for i, old, new in [(0, "POLLNVAL", "POLLERR"), (1, "NULL", "0x2000"),
                            (2, "0x2000", "0x2001"), (3, "0x2000", "0x2004"),
                            (4, "0x2000", "0x0"), (5, "2147483647", "0"),
                            (6, "tv_sec=0", "tv_sec=1"), (7, "WAKE_PRIVATE", "WAKE"),
                            (9, "ETIMEDOUT", "EINVAL"), (14, "NULL", "{tv_sec=0, tv_nsec=0}"),
                            (15, "12345", "-12345"), (16, "= 0", "= 1")]:
            with self.subTest(row=i, old=old, new=new):
                rows = sample()
                self.assertIn(old, rows[i])
                rows[i] = rows[i].replace(old, new)
                with self.assertRaises(ValueError):
                    trace(rows)
        with self.assertRaises(ValueError):
            trace(sample()[:-1])
        with self.assertRaises(ValueError):
            trace(sample()[0:3] + sample()[2:])
