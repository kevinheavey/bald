"""Validate atomic publication and its rollback with the renameat2 syscall denied."""
import errno
import os
from pathlib import Path
import subprocess
import tempfile

from rename_calls import snapshot


def linux_name(code):
    return "EOPNOTSUPP" if code == errno.EOPNOTSUPP else errno.errorcode[code]


def answer(code=0, injected=False):
    if not code:
        return "0"
    suffix = " (INJECTED)" if injected else ""
    return f"-1 {linux_name(code)} ({os.strerror(code)}){suffix}"


def exercise(binary, direct=False):
    # The small direct wrapper client has constant paths for proof. The
    # application client uses the naming convention of a second link.
    new, old = ("new", "old") if direct else (".out.bald-1729-3", ".out.bald-old-1729-3")
    columns = [] if direct else ["publish"]
    exchange = f'renameat2(AT_FDCWD, "{new}", AT_FDCWD, "out", RENAME_EXCHANGE) = '
    park = f'rename("out", "{old}") = '
    publish = f'rename("{new}", "out") = '
    restore = f'rename("{old}", "out") = '
    failure = answer(errno.EIO, True)
    denied = exchange + answer(errno.ENOSYS, True)
    disabled = ["renameat2:error=ENOSYS"]
    tried = []

    def check(name, calls, result, where, faults=()):
        with tempfile.TemporaryDirectory() as temp:
            d = Path(temp)
            if name != "missing":
                (d / new).write_bytes(b"new")
            if name == "directory":
                (d / "out").mkdir()
            elif name == "dangling":
                (d / "out").symlink_to("absent")
            elif name == "peer":
                (d / "out").hardlink_to(d / new)
            elif name != "fresh":
                (d / "out").write_bytes(b"old")
            (d / "unrelated").write_bytes(b"other")
            expected = snapshot(d)
            if where == "installed":
                expected["out"] = expected.pop(new)
            elif where == "swapped":
                expected[new], expected["out"] = expected["out"], expected[new]
            elif where == "aside":
                expected[old] = expected.pop("out")
                expected["out"] = expected.pop(new)
            elif where == "restore_failed":
                expected[old] = expected.pop("out")
            elif where != "unchanged":
                raise ValueError("unknown publication outcome")
            argv = ["strace", "-qq", "-etrace=rename,renameat,renameat2,unlink,unlinkat,link,linkat"]
            argv.extend("-einject=" + f for f in faults)
            p = subprocess.run([*argv, binary, *columns], cwd=d, capture_output=True,
                               env=dict(os.environ, LC_ALL="C"), timeout=20, check=True)
            log = [" ".join(row.split()) for row in p.stderr.decode().splitlines()]
            if log != calls or p.stdout != (result + "\n").encode() or snapshot(d) != expected:
                raise ValueError(f"publication mismatch {name}, got {p.stdout!r} and {log}")
            tried.append(name)

    for entry in ("regular", "dangling", "peer"):
        check(entry, [exchange + "0"], "0" if direct else new, "swapped")
    check("unavailable", [denied, park + "0", publish + "0"],
          "-38\n0\n0" if direct else old, "aside", disabled)
    check("park_failed", [denied, park + failure],
          "-38\n-5" if direct else "error 5", "unchanged", [*disabled, "rename:error=EIO:when=1"])
    check("rollback", [denied, park + "0", publish + failure, restore + "0"],
          "-38\n0\n-5\n0" if direct else "error 5", "unchanged", [*disabled, "rename:error=EIO:when=2"])
    check("restore_failed", [denied, park + "0", publish + failure, restore + failure],
          "-38\n0\n-5\n-5" if direct else "error 5", "restore_failed", [*disabled, "rename:error=EIO:when=2+1"])
    if not direct:
        check("fresh", [publish + "0"], "new", "installed", disabled)
        check("directory", [], "directory", "unchanged")
        missing = answer(errno.ENOENT)
        check("missing", [exchange + missing, park + "0", publish + missing, restore + "0"],
              "error 2", "unchanged")
        for code in (errno.EOPNOTSUPP, errno.EINVAL):
            check(linux_name(code), [exchange + answer(code, True), park + "0", publish + "0"],
                  old, "aside", [f"renameat2:error={linux_name(code)}"])
    return tried

