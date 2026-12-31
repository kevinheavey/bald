"""Negative controls for the Linux early-exit comparison."""
import copy
import unittest
from unittest.mock import patch

import exit_calls
import exit_pages
import subprocess_exit

HEADERS = """
Elf file type is DYN (Position-Independent Executable file)
  LOAD 0x000 0x0123 0x0123 0x02000 0x02000 R 0x1000
  LOAD 0x100 0x3000 0x3000 0x02000 0x02000 R E 0x1000
  LOAD 0x200 0x6000 0x6000 0x01000 0x08000 RW 0x1000
  LOAD 0x300 0xf000 0xf000 0x00100 0x00100 R 0x1000
"""
TRACE = """
madvise(0x99000, 4096, MADV_DONTNEED) = 0
clone(child_stack=NULL, flags=SIGCHLD) = 31
madvise(0x81000, 4096, MADV_DONTNEED) = 0
madvise(0x83000, 8192, MADV_DONTNEED) = 0
madvise(0x7f200000, 12288, MADV_DONTNEED) = 0
"""


class Release(unittest.TestCase):
    def test_post_notification_child_must_exit(self):
        with patch("exit_calls.os.waitpid", return_value=(31, 3 << 8)) as wait:
            exit_calls.reap(30, 31)
            wait.assert_called_once_with(-30, exit_calls.os.WNOHANG)
        for wrong in [(32, 3 << 8), (31, 0), (31, 9)]:
            with patch("exit_calls.os.waitpid", return_value=wrong), self.assertRaises(ValueError):
                exit_calls.reap(30, 31)
        with patch("exit_calls.os.waitpid", return_value=(0, 0)), patch(
                "exit_calls.time.monotonic", side_effect=[1, 11]), self.assertRaisesRegex(ValueError, "did not exit"):
            exit_calls.reap(30, 31)

    def test_full_pages_of_nonwritable_segments(self):
        self.assertEqual(exit_pages.verify(HEADERS, TRACE), [(4096, 4096), (12288, 8192)])

    def test_detect_changed_fork_geometry_and_errors(self):
        for altered in [
            TRACE.replace("clone(", "read("),
            TRACE.replace("0x83000", "0x84000"),
            TRACE.replace("8192", "4096"),
            TRACE.replace("0x81000", "0x81001"),
            TRACE.replace("8192, MADV_DONTNEED) = 0", "8192, MADV_DONTNEED) = -1 EINVAL"),
            TRACE + "madvise(0x88000, 4096, MADV_DONTNEED) = 0\n",
        ]:
            with self.subTest(trace=altered), self.assertRaises(ValueError):
                exit_pages.verify(HEADERS, altered)
        for altered in ["RW", "RWE", "R W", "R WE"]:
            with self.subTest(flags=altered):
                self.assertEqual(exit_pages.segments(HEADERS.replace("RW", altered)), exit_pages.segments(HEADERS))


class Transfers(unittest.TestCase):
    def setUp(self):
        self.body = b"close(libc::STDOUT_FILENO);\nclose(libc::STDERR_FILENO);"
        sites = []
        for number, name in enumerate(("libc::STDOUT_FILENO", "libc::STDERR_FILENO"), 1):
            constant = dict(path="libc::new::common::posix::unistd::" + name.split("::")[-1], value=number)
            start = self.body.index(name.encode())
            sites.append(dict(file="lib.rs", argument=name, start=start, end=start + len(name),
                              constant=constant, target="nix:callee", source="libc:" + name, method="std:transfer"))
        self.report = dict(sites=sites, original_implementation="std:identity",
                           projected_constants={s["source"]: s["source"] + "_new" for s in sites},
                           wrapped_implementations=["bald_subprocess:lib", "bald_subprocess:test"],
                           unread_location_files=["windows.rs"])

    def test_only_constructor_changes(self):
        text = subprocess_exit.transfers(self.body, self.report)
        self.assertEqual(text, b"close(crate::__BaldRawFd(libc::STDOUT_FILENO));\n"
                         b"close(crate::__BaldRawFd(libc::STDERR_FILENO));\n" + subprocess_exit.ADAPTER.read_bytes())

    def test_reject_moved_or_retargeted_sites(self):
        for key, value in [("start", 0), ("end", 18), ("file", "windows.rs"), ("argument", "other"),
                           ("target", "nix:other"), ("source", "renamed:constant"), ("method", "other:transfer")]:
            wrong = copy.deepcopy(self.report)
            wrong["sites"][0][key] = value
            with self.subTest(field=key), self.assertRaises(ValueError):
                subprocess_exit.transfers(self.body, wrong)

    def test_reject_changed_declaration_providers(self):
        key, other = self.report["projected_constants"]
        for replacement in [key, other, "foreign:constant", self.report["projected_constants"][other]]:
            wrong = copy.deepcopy(self.report)
            wrong["projected_constants"][key] = replacement
            with self.assertRaises(ValueError):
                subprocess_exit.transfers(self.body, wrong)
        for field, value in (("path", "libc::elsewhere"), ("value", 2)):
            wrong = copy.deepcopy(self.report)
            wrong["sites"][0]["constant"][field] = value
            with self.assertRaises(ValueError):
                subprocess_exit.transfers(self.body, wrong)

    def test_reject_missing_configs(self):
        for key in ("sites", "wrapped_implementations", "unread_location_files"):
            wrong = copy.deepcopy(self.report)
            wrong[key].pop()
            with self.subTest(field=key), self.assertRaises(ValueError):
                subprocess_exit.transfers(self.body, wrong)
