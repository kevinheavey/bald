"""Changes in loader source, argument ownership and re-expansion must fail the comparison."""
import unittest

import loader_replay as audit
from loader_calls import check_trace


class Replay(unittest.TestCase):
    def test_qualification(self):
        original = (b"use std::os::unix::process::CommandExt;\n"
                    b"fn replay() { let program = x.map(ToOwned::to_owned); }\n"
                    b"fn run() { std::process::Command::new(path); }\n")
        published = (b"use ::rt_command          ::CommandExt;\n"
                     b"fn replay() { let program = x.map(<::std::ffi::OsStr as ToOwned>::to_owned); }\n"
                     b"fn run() { ::rt_command::Command::new(path); }\n" + audit.EXPORTS)
        site = dict(file="lib.rs", byte=original.index(b"ToOwned"), before=audit.ITEM, after=audit.QUALIFIED,
                    receiver="std::ffi::OsStr", library=True, test=True)
        edit = dict(rule="explicit ToOwned receiver", classification="compatibility", sites=[site],
                    comparisons=[dict(records=10, sha256="1" * 64), dict(records=21, sha256="a" * 64)])
        edits = [edit, dict(rule="resolved method forwarding"), dict(rule="process command builder"),
                 dict(rule="application binding re-export"), dict(rule="packed integer records")]
        audit.check_edit(edits, original, published)
        for row, key, value in [(site, "library", False), (site, "test", False), (site, "byte", 0),
                                (site, "receiver", "str"), (edit, "comparisons", [])]:
            old, row[key] = row[key], value
            with self.assertRaises(ValueError):
                audit.check_edit(edits, original, published)
            row[key] = old
        for old, new in [(b"OsStr", b"Path"), (b"x.map", b"y.map"), (b"command", b"other")]:
            with self.assertRaises(ValueError):
                audit.check_edit(edits, original, published.replace(old, new))

    def test_private_descriptor(self):
        rows = ('fcntl(4, F_GETFD) = 0\nread(4, "file", 4) = 4\nread(4, "@rsp\\0", 8) = 5\n'
                'read(4, "", 3) = 0\nclose(4) = 0\n')
        check_trace(rows, 4, "transfer", 9, "rsp")
        for old, new in [("F_GETFD", "F_GETFL"), ("close(4)", "close(3)"), ("= 5", "= 4"),
                         ("close(4)", "close(4) = 0\nclose(4)"), ("read(4", "read(3")]:
            with self.assertRaises(ValueError):
                check_trace(rows.replace(old, new), 4, "transfer", 9, "rsp")
        with self.assertRaises(ValueError):
            check_trace(rows + 'openat(AT_FDCWD, "rsp", O_RDONLY) = 4\n', 4, "transfer", 9, "rsp")

    def test_unauthorized_and_missing(self):
        check_trace("close(5) = 0", 4, "ignored", 0, "rsp")
        for bad in ["fcntl(1, F_GETFD) = 0", "close(4) = 0", 'read(4, "", 2) = 0']:
            with self.assertRaises(ValueError):
                check_trace(bad, 4, "ignored", 0, "rsp")
        closed = "fcntl(99, F_GETFD) = -1 EBADF (Bad file descriptor)"
        check_trace(closed, 99, "closed", 0, "rsp")
        with self.assertRaises(ValueError):
            check_trace(closed + "\nclose(99) = -1 EBADF (Bad file descriptor)", 99, "closed", 0, "rsp")
