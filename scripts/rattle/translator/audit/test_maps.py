"""Check mapping evidence independently of a live linker."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import subprocess

import link_workload as linker


GOOD = """mmap(NULL, 4096, PROT_READ, MAP_PRIVATE, 3</tmp/a.o>, 0) = 0xabcde
madvise(0xabcde, 4096, MADV_SEQUENTIAL) = 0
mprotect(0xabcde, 8192, PROT_WRITE) = -1 ENOMEM (Cannot allocate memory)
munmap(0xabcde, 4096) = 0
"""
DETACHED = ["???(", "???( <detached ...>", "???()                            = ?",
            "mmap(NULL, 4096) = ?", "mmap(NULL <detached ...>", "munmap(0xabcde, 4096) = ? <unavailable>"]


class TraceTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.folder = Path(directory.name)
        self.path = self.folder / "map.1"

    def test_record_outcomes(self):
        self.path.write_text(GOOD)
        actual = linker.map_records(self.folder)
        self.assertEqual(actual, dict(
            syscalls=dict(mmap=1, madvise=1, mprotect=1, munmap=1),
            errors={"mprotect ENOMEM": 1}, files={"a.o": 1}, advice={"MADV_SEQUENTIAL": 1}))

    def test_only_incomplete_terminal_records_are_retryable(self):
        for fragment in DETACHED:
            with self.subTest(fragment=fragment):
                self.path.write_text(GOOD + fragment)
                self.assertIsNone(linker.map_records(self.folder))
                self.path.write_text(fragment + "\n" + GOOD)
                with self.assertRaises(ValueError):
                    linker.map_records(self.folder)
        for fragment in ["mmap(NULL, 4096) = garbage", "unlink() = ?", "???() = 0", "unlink() = 0"]:
            with self.subTest(fragment=fragment), self.assertRaises(ValueError):
                self.path.write_text(GOOD + fragment)
                linker.map_records(self.folder)

    def sample(self, cmd, **kwargs):
        base = Path(cmd[cmd.index("-o") + 1])
        base.with_suffix(".1").write_text(GOOD + self.tail.pop())
        return subprocess.CompletedProcess(cmd, 0, b"", b""), {}

    def exercise(self):
        with (patch.object(linker, "observed", self.sample), patch.object(linker, "TIMED", ["rust"]),
              patch("builtins.print")):
            return linker.maps(self.folder, self.folder, "valid", make=lambda *args: [], finish=lambda w: "valid")

    def test_only_the_successful_retry_is_counted(self):
        self.tail = ["", DETACHED[0]]
        row = self.exercise()["rust"]
        self.assertEqual(row["syscalls"]["mmap"], 1)
        self.assertEqual(row["discarded_incomplete"], 1)
        self.assertFalse(self.tail)

    def test_missing_evidence_stays_a_failure(self):
        self.tail = [DETACHED[0]] * linker.MAX_MAP_ATTEMPTS
        with self.assertRaisesRegex(ValueError, "incomplete mapping traces"):
            self.exercise()
        self.assertFalse(self.tail)


if __name__ == "__main__":
    unittest.main()
