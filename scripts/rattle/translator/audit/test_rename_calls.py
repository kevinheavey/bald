import errno
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import publication
import rename_calls as calls


class Renames(unittest.TestCase):
    def test_every_length_is_the_actual_syscall_spelling(self):
        for n in (255, 256, 383, 384, 385, 4094, 4095, 4096, 4097):
            for name in (b"src", b"out"):
                path = calls.padded(name, n)
                self.assertEqual(len(path), n)
                self.assertEqual(Path(path.decode()), Path(name.decode()))

    def test_only_overlong_paths_skip_the_kernel_differently(self):
        examples = list(calls.cases())
        self.assertGreaterEqual(len(examples), 64)
        self.assertEqual(len(set(examples)), len(examples))
        for case in examples:
            mismatch = calls.trace(case, False) != calls.trace(case, True)
            self.assertEqual(mismatch, max(len(case.source), len(case.dest)) >= 4096
                             and b"\0" not in case.source + case.dest)
        self.assertIn(calls.Case(b"", calls.padded(b"out", 4096), error=errno.ENOENT, kind="absent"), examples)

    def test_reject_replacement_copy_wrong_syscall_or_result(self):
        case = calls.Case()

        def run(args, *, cwd, **kwargs):
            old, new = cwd / "src", cwd / "out"
            if mutation == "copy":
                new.write_bytes(old.read_bytes())
                old.unlink()
            else:
                old.rename(new)
            log = calls.trace(case, True)
            if mutation == "syscall":
                log = log.replace("rename(", "renameat2(")
            if mutation == "extra":
                log += "\n" + log
            response = b"error 5\n" if mutation == "status" else b"ok\n"
            return subprocess.CompletedProcess(args, 0, response, log.encode())

        with patch("rename_calls.subprocess.run", run), patch("rename_calls.cases", return_value=[case]):
            mutation = None
            self.assertEqual(calls.exercise(Path("/unused"), True)["cases"], 1)
            for mutation in ("copy", "syscall", "extra", "status"):
                with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "rename mismatch"):
                    calls.exercise(Path("/unused"), True)

    def test_swapping_content_is_not_exchanging_files(self):
        def run(args, *, cwd, **kwargs):
            first = cwd / "new"
            second = cwd / "out"
            first.write_bytes(b"old")
            second.write_bytes(b"new")
            log = b'renameat2(AT_FDCWD, "new", AT_FDCWD, "out", RENAME_EXCHANGE) = 0\n'
            return subprocess.CompletedProcess(args, 0, b"0\n", log)

        with patch("publication.subprocess.run", run), self.assertRaisesRegex(ValueError, "mismatch regular"):
            publication.exercise(Path("/unused"), direct=True)

