"""Compare file lease results under real kernel conflicts on Linux tmpfs."""
from contextlib import contextmanager
import ctypes
import mmap
import os
from pathlib import Path
import re
import select
import signal
import subprocess
import sys
import tempfile
from time import monotonic


@contextmanager
def writable(file):
    # Keep the mapping alive while closing *all* writable descriptors.
    # Python's mmap object on 3.12 also keeps a duplicate descriptor.
    host = ctypes.CDLL(None, use_errno=True)
    host.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int,
                          ctypes.c_int, ctypes.c_int, ctypes.c_long]
    host.mmap.restype = ctypes.c_void_p
    host.munmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
    host.munmap.restype = ctypes.c_int
    length = os.fstat(file.fileno()).st_size
    base = host.mmap(None, length, mmap.PROT_READ | mmap.PROT_WRITE, mmap.MAP_SHARED, file.fileno(), 0)
    if base == ctypes.c_void_p(-1).value:
        raise OSError(ctypes.get_errno(), "could not map test file")
    try:
        file.close()
        yield
    finally:
        if host.munmap(base, length) != 0:
            raise OSError(ctypes.get_errno(), "could not unmap test file")


def expect(process, phase):
    output = bytearray()
    until = monotonic() + 6
    while not output.endswith(b"\n"):
        if len(output) > 40 or not select.select([process.stdout], [], [], max(0, until - monotonic()))[0]:
            raise RuntimeError(f"waiting for {phase} after {output!r}")
        ch = os.read(process.stdout.fileno(), 1)
        if not ch:
            raise RuntimeError(f"unexpected EOF waiting for {phase} after {output!r}")
        output.extend(ch)
    if output != (phase + "\n").encode():
        raise RuntimeError(f"expected {phase}, found {output!r}")


def proceed(process):
    process.stdin.write(b"go\n")
    process.stdin.flush()


def write_through_alias(folder, peer, data):
    # The watcher has to wake independently. A missing notification
    # would leave the opener waiting for the kernel's lease timeout.
    code = "from pathlib import Path; import sys; Path('peer').write_bytes(sys.stdin.buffer.read())"
    subprocess.run([sys.executable, "-I", "-B", "-c", code], input=data,
                   check=True, cwd=folder, timeout=5)
    if peer.read_bytes() != data:
        raise ValueError("write through the hard link did not complete")


def exercise(folder, image, trace):
    primary, peer, other = (folder / name for name in ("primary", "peer", "other"))
    primary.write_bytes(b"original")
    other.write_bytes(b"other")
    args = (["strace", "-ff", "-o", "worker", "-qq", "-e",
             "trace=fcntl,signalfd4,rt_sigprocmask,poll,ppoll"] if trace else [])
    with (folder / "diagnostics").open("wb") as log:
        proc = subprocess.Popen([*args, image], cwd=folder, stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, stderr=log, start_new_session=True,
                                env=dict(os.environ, LC_ALL="C"))
        try:
            expect(proc, "link")
            os.link(primary, peer)
            if peer.read_bytes() != b"original":
                raise ValueError("changing the link count changed the file")
            proceed(proc)
            expect(proc, "break")
            write_through_alias(folder, peer, b"modified")
            proceed(proc)
            expect(proc, "writer")
            with primary.open("r+b") as file:
                proceed(proc)
                expect(proc, "map")
                with writable(file):
                    proceed(proc)
                    expect(proc, "unmap")
            proceed(proc)
            expect(proc, "drop")
            write_through_alias(folder, peer, b"released")
            proceed(proc)
            expect(proc, "complete")
            rest, _ = proc.communicate(timeout=6)
            if (proc.returncode != 0 or rest or (folder / "diagnostics").stat().st_size
                    or primary.read_bytes() != b"released" or other.read_bytes() != b"other"):
                raise RuntimeError(f"unexpected process result {proc.returncode}, {rest!r}")
        finally:
            if proc.poll() is None:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait()
            proc.stdin.close()
            proc.stdout.close()


def check_trace(logs):
    stats = dict(busy=0, granted=0, confirmed=0, interrupted=0)
    for tid, text in logs.items():
        lines = [line for line in text.splitlines()
                 if re.search(r"F_SETOWN_EX|F_(?:SET|GET)LEASE|signalfd4\(|"
                              r"rt_sigprocmask\(SIG_BLOCK, \[IO\]|^p?poll\(\[\{fd=\d+, events=POLLIN\}", line)]
        if not lines:
            continue
        if len(lines) < 4 or lines[0] != "rt_sigprocmask(SIG_BLOCK, [IO], NULL, 8) = 0":
            raise ValueError(f"missing thread signal mask {tid}")
        signal_fd = re.fullmatch(r"signalfd4\(-1, \[IO\], 8, SFD_CLOEXEC\)\s+= (\d+)", lines[1])
        owner = re.fullmatch(r"fcntl\((\d+), F_SETOWN_EX, \{type=F_OWNER_TID, pid=(\d+)\}\)\s+= 0", lines[2])
        if not signal_fd or not owner or owner[2] != tid or owner[1] == signal_fd[1]:
            raise ValueError(f"invalid signal delivery or lease owner {lines}")
        fd = owner[1]
        grant = re.fullmatch(rf"fcntl\({fd}, F_SETLEASE, F_RDLCK\)\s+= (.*)", lines[3])
        if not grant:
            raise ValueError(f"invalid read lease {lines}")
        if grant[1] == "-1 EAGAIN (Resource temporarily unavailable)" and len(lines) == 4:
            stats["busy"] += 1
            continue
        if grant[1] != "0" or len(lines) not in (5, 6):
            raise ValueError(f"unexpected lease outcome {lines}")
        stats["granted"] += 1
        poll = re.fullmatch(
            r"poll\(\[\{fd=(\d+), events=POLLIN\}, \{fd=(\d+), events=POLLIN\}\], 2, -1\)\s+= ([12]) \(\[(.+)\]\)",
            lines[4])
        if not poll or poll[2] != signal_fd[1] or len({poll[1], poll[2], fd}) != 3:
            raise ValueError(f"expected the wake socket and signal descriptor {lines}")
        wakes = re.split(r", (?=\{fd=)", poll[4])
        stop = [f"{{fd={poll[1]}, revents=POLLIN{hup}}}" for hup in ("", "|POLLHUP")]
        notified = f"{{fd={poll[2]}, revents=POLLIN}}"
        if (len(wakes) != int(poll[3])
                or (wakes != [notified] and (wakes[0] not in stop or wakes[1:] not in ([], [notified])))):
            raise ValueError(f"unexpected lease events {lines}")
        if notified in wakes:
            if len(lines) != 5:
                raise ValueError(f"queried a signalled lease {lines}")
            stats["interrupted"] += 1
        elif len(lines) != 6 or not re.fullmatch(
                rf"fcntl\({fd}, F_GETLEASE\)\s+= (?:0 \(F_RDLCK\)|2 \(F_UNLCK\))", lines[5]):
            raise ValueError(f"missing final lease query {lines}")
        elif lines[5].endswith("(F_RDLCK)"):
            stats["confirmed"] += 1
    # An abandoned lease can see either notification first. Only three
    # successful finish() calls and one writer interruption are mandatory.
    if not (stats["busy"] == 2 and stats["granted"] == 5
            and stats["confirmed"] >= 3 and stats["interrupted"] >= 1):
        raise ValueError(f"incomplete lease trace {stats}")
    return stats


def check(image):
    result = {}
    for trace in (False, True):
        with tempfile.TemporaryDirectory(dir="/dev/shm") as tmp:
            folder = Path(tmp)
            exercise(folder, image, trace)
            if trace:
                result = check_trace({p.suffix[1:]: p.read_text() for p in folder.glob("worker.*")})
    return result

