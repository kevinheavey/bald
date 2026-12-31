"""Check Bald's GNU make jobserver against real Linux descriptors and syscall errors."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import re
import subprocess
import tempfile


def trace_calls(log, mode, fds, path, rattle):
    """Check both the order of descriptor validation and the exact flags on each private reopen."""
    reader, writer, _, other = fds
    flags = "|O_NOCTTY" if rattle else ""
    rows = log.splitlines()
    stat_calls = [x for x in rows if x.startswith("fstat(")]
    positions = [i for i, x in enumerate(stat_calls, 1) if any(x.startswith(f"fstat({fd},") for fd in fds)]
    expected = []

    def get(fd, write=False):
        result = "0x1 (flags O_WRONLY)" if write else "0 (flags O_RDONLY)"
        expected.append(re.escape(f"fcntl({fd}, F_GETFL) = {result}"))

    def stat(fd, fail):
        result = (r"0x[0-9a-f]+\) = -1 EIO \(Input/output error\) \(INJECTED\)" if fail
                  else r"\{st_mode=S_IFIFO\|\d+, st_size=0, \.\.\.\}\) = 0")
        expected.append(rf"fstat\({fd}, " + result)

    def reopen(fd, access):
        call = f'openat(AT_FDCWD, "/proc/self/fd/{fd}", {access}{flags}|O_NONBLOCK|O_CLOEXEC)'
        expected.append(re.escape(call) + r" = ([0-9]+)")

    if mode in ("fifo", "regular"):
        call = f'openat(AT_FDCWD, "{path}", O_RDONLY{flags}|O_CLOEXEC|O_PATH)'
        node, = re.findall(re.escape(call) + r"\s+= (\d+)", log)
        expected.append(re.escape(call) + rf" = ({node})")
        kind = "S_IFIFO" if mode == "fifo" else "S_IFREG"
        expected.append(rf'statx\({node}, "", AT_STATX_SYNC_AS_STAT\|AT_EMPTY_PATH, STATX_ALL, '
                        rf'\{{.*stx_mode={kind}\|\d+, .*\}}\) = 0')
        if mode == "fifo":
            reopen(node, "O_RDONLY")
            reopen(node, "O_WRONLY")
    elif mode == "closed":
        expected.append(re.escape("fcntl(202020, F_GETFL) = -1 EBADF (Bad file descriptor)"))
    elif mode == "reversed":
        get(writer, True)
    elif mode in ("pipe", "mismatch", "read_stat", "write_stat"):
        get(reader)
        stat(reader, mode == "read_stat")
        if mode != "read_stat":
            fd = other if mode == "mismatch" else writer
            get(fd, True)
            stat(fd, mode == "write_stat")
        if mode == "pipe":
            reopen(reader, "O_RDONLY")
            reopen(writer, "O_WRONLY")
    else:
        raise ValueError("unreviewed jobserver mode")

    def relevant(row):
        if row.startswith("fstat("):
            return any(row.startswith(f"fstat({i},") for i in fds)
        if row.startswith("openat("):
            return '"/proc/self/fd/' in row or f'"{path}"' in row
        return row.startswith(("fcntl(", "statx("))

    seen = [re.sub(r"\s+= ", " = ", row) for row in rows if relevant(row)]
    opened = set()
    for pattern, actual in zip(expected, seen, strict=True):
        match = re.fullmatch(pattern, actual)
        if not match:
            raise ValueError(f"unexpected jobserver syscall in {mode} {actual}")
        if match.groups():
            fd = int(match[1])
            if fd in opened or fd in fds or fd < 3:
                raise ValueError("expected independent jobserver descriptors")
            opened.add(fd)
    return positions


def tokens(fd, expected):
    os.set_blocking(fd, False)
    try:
        data = os.read(fd, 4096)
    except BlockingIOError:
        data = b""
    # The jobserver may return tokens in any order. Byte values and multiplicities matter.
    if sorted(data) != sorted(expected):
        raise ValueError(f"changed token bytes {data!r} expected {expected!r}")


def run(exe, folder, mode, priority, size, rattle, fault=None):
    path = folder / ("regular" if mode == "regular" else "channel")
    with ExitStack() as stack:
        def hold(fd):
            stack.callback(os.close, fd)
            return fd

        if mode == "fifo":
            r = hold(os.open(path, os.O_RDONLY | os.O_NONBLOCK))
            w = hold(os.open(path, os.O_WRONLY | os.O_NONBLOCK))
        else:
            r, w = map(hold, os.pipe())
        r2, w2 = map(hold, os.pipe())
        fds = (r, w, r2, w2)
        auth = {"fifo": f"fifo:{path}", "regular": f"fifo:{path}", "reversed": f"{w},{r}",
                "mismatch": f"{r},{w2}", "closed": "202020,202021"}.get(mode, f"{r},{w}")
        data = b"\xff\x00a"[:size]
        if data and os.write(w, data) != len(data):
            raise ValueError("short jobserver setup write")

        def flags():
            return tuple(fcntl.fcntl(fd, fcntl.F_GETFL) for fd in fds)

        original = flags()
        env = dict(os.environ, CARGO_MAKEFLAGS=f"-j --jobserver-auth=bad --jobserver-auth={auth} -- --jobserver-auth=bad")
        trace = folder / "syscalls"
        inject = ["-e", f"inject=fstat:error=EIO:when={fault}"] if fault else []
        cmd = ["strace", "-qq", "-s", "4096", "-e", "trace=fcntl,fstat,statx,openat",
               *inject, "-o", trace, exe, priority, str(size)]
        p = subprocess.run(cmd, env=env, pass_fds=fds, capture_output=True, timeout=15, stdin=subprocess.DEVNULL)
        expected = f"returned {size}\n".encode() if mode in ("pipe", "fifo") else b"unavailable\n"
        if p.returncode or p.stdout != expected or p.stderr or flags() != original:
            raise ValueError(f"jobserver {mode} {priority} {size} {p.returncode} {p.stdout!r} {p.stderr[:300]!r}")
        tokens(r, data)
        tokens(r2, b"")
        return trace_calls(trace.read_text(), mode, fds, path, rattle)


def exercise(exe, rattle):
    summary = {}
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        os.mkfifo(root / "channel")
        (root / "regular").touch()
        for priority in ("build", "link"):
            for mode in ("pipe", "fifo", "reversed", "mismatch", "closed", "regular"):
                sizes = (0, 1, 3) if mode in ("pipe", "fifo") else (1,)
                for size in sizes:
                    positions = run(exe, root, mode, priority, size, rattle)
                    summary[mode] = summary.get(mode, 0) + 1
                    if mode == "pipe" and size == 1:
                        # Dynamic loader fstat calls differ between Rust and Rattle.
                        # Discover the two ordinals first, then check where EIO occurred.
                        for item, nth in zip(("read_stat", "write_stat"), positions, strict=True):
                            run(exe, root, item, priority, size, rattle, nth)
                            summary[item] = summary.get(item, 0) + 1
    return summary
