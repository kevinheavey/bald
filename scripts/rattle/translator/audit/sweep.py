"""Compare staging names, stale file recovery and bounded device sweeps on Linux."""
import errno
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from publication import answer
from rename_calls import snapshot

# A valid pid_t outside the Linux pid range. The application probes it
# with signal zero to distinguish a gone process from a protected one.
DEAD = 2147483647
OUT = b"out"


def names(binary, base):
    result = subprocess.run([binary, "names", base], capture_output=True, check=True, timeout=10)
    working, aside, tail = result.stdout.split(b"\0")
    prefix = working.removesuffix(f".bald-{DEAD}".encode())
    if (result.stderr or tail or working == prefix or max(len(working), len(aside)) > 255
            or aside != prefix + f".bald-old-{DEAD}".encode()
            or (len(base) <= 220 and prefix != b"." + base)
            or (len(base) > 220 and not re.fullmatch(rb"\.bald-[0-9a-f]{16}", prefix))):
        raise ValueError("unexpected working or rollback path")
    return working, aside


def quote(raw):
    return '"' + "".join(f"\\x{byte:02x}" for byte in raw) + '"'


def trace(raw, worker):
    result = []
    pids = set()
    for row in raw.decode().splitlines():
        match = re.fullmatch(r"\[pid\s+(\d+)\]\s+(.+)", row)
        if bool(match) != worker:
            raise ValueError(f"wrong cleanup thread in {row}")
        if match:
            pids.add(match[1])
            row = match[2]
        result.append(" ".join(row.split()))
    if worker and len(pids) != 1:
        raise ValueError("expected one sweep worker")
    return result


def run(binary, directory, mode, base, faults):
    args = ["strace", "-qq", "-f", "-xx", "-s", "512",
            "-etrace=kill,rename,renameat,renameat2,unlink,unlinkat,link,linkat,rmdir",
            "-einject=renameat2:error=ENOSYS", *("-einject=" + arg for arg in faults)]
    p = subprocess.run([*args, binary, mode, base], cwd=directory, check=True, capture_output=True,
                       env=dict(os.environ, LC_ALL="C"), timeout=20)
    if p.stdout:
        raise ValueError(f"unexpected sweep output {p.stdout!r}")
    return trace(p.stderr, mode == "worker")


def unlink(candidate, rattle, result="0"):
    name = quote(b"./" + candidate)
    syscall = f"unlinkat(AT_FDCWD, {name}, 0)" if rattle else f"unlink({name})"
    return f"{syscall} = {result}"


def create(path, age, link=False):
    if link:
        path.symlink_to("absent")
    else:
        path.write_bytes(b"staged " + os.fsencode(path.name))
    stamp = time.time() - age
    os.utime(path, (stamp, stamp), follow_symlinks=False)


def alive(pid, *, denied=False):
    rc = answer(errno.EPERM, True) if denied else answer(errno.ESRCH) if pid == DEAD else "0"
    return f"kill({pid}, 0) = {rc}"


def bounded(binary, rattle):
    # Use the directory's actual iteration order. Every entry is a candidate.
    with tempfile.TemporaryDirectory() as name:
        d = Path(name)
        for i in range(135):
            create(d / f".out.bald-{DEAD}-{i}", 3600)
        expected = snapshot(d)
        visible = list(expected)[:128]
        calls = []
        for candidate in visible:
            del expected[candidate]
            calls.extend([alive(DEAD), unlink(os.fsencode(candidate), rattle)])
        if run(binary, d, "device", OUT, []) != calls or snapshot(d) != expected or len(expected) != 7:
            raise ValueError("device sweep did not respect the 128-entry limit")


def exercise(binary, rattle):
    if int(Path("/proc/sys/kernel/pid_max").read_text()) >= DEAD:
        raise ValueError("unavailable pid outside the Linux pid range")
    tried = []

    def check(key, candidate, action, *, base=OUT, age=3600, mode="sweep", pid=DEAD,
              current=None, symlink=False, error=False, denied=False):
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            if current:
                create(d / os.fsdecode(base), 0, link=current == "dangling")
            create(d / os.fsdecode(candidate), age, symlink)
            expected = snapshot(d)
            calls = [] if pid is None else [alive(pid, denied=denied)]
            faults = ["kill:error=EPERM"] if denied else []
            rc = answer(errno.EIO, True) if error else "0"
            if action == "restore":
                calls.append(f"rename({quote(b'./' + candidate)}, {quote(base)}) = {rc}")
                if error:
                    faults.append("rename:error=EIO")
                else:
                    expected[os.fsdecode(base)] = expected.pop(os.fsdecode(candidate))
            elif action == "remove":
                calls.append(unlink(candidate, rattle, rc))
                if error:
                    faults.append(("unlinkat" if rattle else "unlink") + ":error=EIO")
                else:
                    del expected[os.fsdecode(candidate)]
            elif action != "keep":
                raise ValueError("unexpected sweep action")
            actual = run(binary, d, mode, base, faults)
            if calls != actual or snapshot(d) != expected:
                raise ValueError(f"wrong {key} sweep, calls {actual} expected {calls}")
            tried.append(key)

    bases = [OUT, b"out\xff", b"x" * 220, b"x" * 221, b"y" * 255, "ø".encode() * 111, b"\xff" * 222]
    spellings = [names(binary, base) for base in bases]
    work, old = spellings[0]
    check("restore", old, "restore", age=610)
    check("restore_link", old + b"-3", "restore", symlink=True, mode="worker")
    check("rename_failed", old, "restore", error=True)
    check("committed", old, "remove", current="file")
    check("dangling", old, "remove", current="dangling")
    check("temporary", work, "remove", mode="device")
    check("unlink_failed", work, "remove", error=True)
    check("recent", old, "keep", age=570)
    check("future", work, "keep", age=-3600)
    check("live", f".out.bald-{os.getpid()}".encode(), "keep", pid=os.getpid())
    check("restricted", old, "keep", denied=True)
    check("parent", work, "keep", mode="parent", pid=None)
    check("foreign", b".other.bald-1", "keep", pid=None)
    check("invalid", b".out.bald-invalid", "keep", pid=None)
    check("outside_pid_t", b".out.bald-4294967295", "keep", pid=None)
    for index, (base, (_, aside)) in enumerate(zip(bases[1:], spellings[1:]), start=1):
        # The application skips a non-UTF-8 prefix. Its hash is ASCII for a long name.
        if index == 1:
            check("invalid_utf8", aside, "keep", base=base, pid=None)
        else:
            check(f"restore_{index}_{len(base)}_bytes", aside, "restore", base=base)
    bounded(binary, rattle)
    digest = sha256(b"\0".join(name for pair in spellings for name in pair)).hexdigest()
    return dict(cases=tried, device_removed=128, device_retained=7,
                path_pairs=len(spellings), paths_sha256=digest)

