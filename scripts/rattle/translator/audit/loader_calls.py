"""Check the Linux handoff of expanded arguments through a private inherited descriptor."""
import os
from pathlib import Path
import re
import socket
import subprocess
import tempfile

MAGIC = b"bald-expanded-arguments\0"
OPTION = "--bald-internal-expanded-arguments-fd="


def check_trace(log, fd, action, consumed, response):
    if any(s.startswith("openat(") and str(response) in s for s in log.splitlines()):
        raise ValueError("response file opened again")
    rows = [re.sub(r"\s+= ", " = ", s) for s in log.splitlines()
            if re.match(rf"(?:read|fcntl|close)\({fd}(?:,|\))", s)]
    controls = [s for s in log.splitlines() if s.startswith("fcntl(")]
    if len(controls) != (0 if action == "ignored" else 1):
        raise ValueError("extra or missing descriptor checks")
    if action == "ignored":
        if rows:
            raise ValueError("touched a descriptor without the unique replay option")
        return
    if action == "closed":
        if rows != [f"fcntl({fd}, F_GETFD) = -1 EBADF (Bad file descriptor)"]:
            raise ValueError("wrong check for a closed replay descriptor")
        return
    if (action != "transfer" or len(rows) < 3 or rows[0] != f"fcntl({fd}, F_GETFD) = 0"
            or rows[-1] != f"close({fd}) = 0"):
        raise ValueError(f"missing descriptor validation or close {rows[:2]} {rows[-1:]}")
    observed = 0
    for row in rows[1:-1]:
        match = re.fullmatch(rf'read\({fd}, ".*"(?:\.\.\.)?, \d+\) = (\d+)', row)
        if not match:
            raise ValueError(f"unexpected operation on the inherited descriptor {row}")
        observed += int(match[1])
    if observed != consumed:
        raise ValueError(f"expected {consumed} bytes, observed {observed}")


def exercise(exe):
    counts = dict(cases=0, replayed=0, invalid_invocation=0, environment=0)
    with tempfile.TemporaryDirectory() as name:
        home = Path(name)
        response = home / "second-response-file"
        response.write_bytes(b"must not be expanded")
        log = home / "trace"

        def probe(fd, args, expected, action, consumed, program="bytes"):
            cmd = ["strace", "-qq", "-e", "trace=fcntl,read,openat,close", "-s", "256", "-o", log,
                   exe, program, *args]
            output = expected
            if expected not in (b"\x02", b"\x03"):
                prefix = b"LiNk.ExE\xff" if program == "bytes" else b""
                output = expected[:1] + prefix + b"\0" + expected[1:]
            proc = subprocess.run(cmd, capture_output=True, pass_fds=() if action == "closed" else (fd,),
                                  env=dict(os.environ, LC_ALL="C"), stdin=subprocess.DEVNULL, timeout=30)
            if proc.returncode or proc.stdout != output or proc.stderr:
                raise ValueError(f"unexpected response for {args!r} {proc.returncode} "
                                 f"{proc.stdout[:120]!r} {proc.stderr[:200]!r}")
            check_trace(log.read_text(), fd, action, consumed, response)
            counts["cases"] += 1
            counts[action] = counts.get(action, 0) + 1
            kind = ("passthrough", "replayed", "invalid_invocation", "environment")[expected[0]]
            counts[kind] = counts.get(kind, 0) + 1

        def memfd(data, expected, program="bytes", consumed=None):
            fd = os.memfd_create("test-arguments", os.MFD_CLOEXEC)
            try:
                if fd < 3 or os.write(fd, data) != len(data):
                    raise ValueError("incomplete descriptor setup")
                os.lseek(fd, 0, os.SEEK_SET)
                length = len(data) if consumed is None else consumed
                probe(fd, [OPTION + str(fd)], expected, "transfer", length, program)
                if os.lseek(fd, 0, os.SEEK_CUR) != length:
                    raise ValueError("changed argument descriptor offset")
            finally:
                os.close(fd)

        large = b"\0@" + bytes(response) + b"\0a 'quote' and spaces\0" + b"x" * (3 << 20) + b"\0\0"
        for body in (b"", b"\0", "a\0\0東京\0".encode(), large):
            for program in ("none", "bytes"):
                memfd(MAGIC + body, b"\x01" + body, program)
        for invalid in (b"", MAGIC[:-1], MAGIC + b"no terminator", MAGIC + b"\xff\0"):
            memfd(invalid, b"\x03" if len(invalid) < len(MAGIC) else b"\x02")
        memfd(b"?" * (len(MAGIC) + 20), b"\x02", consumed=len(MAGIC))
        with tempfile.TemporaryFile() as fallback:
            payload = MAGIC + b"argument\0"
            fallback.write(payload)
            fallback.seek(0)
            fd = fallback.fileno()
            probe(fd, [OPTION + str(fd)], b"\x01argument\0", "transfer", len(payload))
        receiver, peer = socket.socketpair()
        with receiver, peer:
            payload = MAGIC + b"token\0"
            peer.sendall(payload)
            peer.shutdown(socket.SHUT_WR)
            fd = receiver.fileno()
            probe(fd, [OPTION + str(fd)], b"\x01token\0", "transfer", len(payload))
        with tempfile.TemporaryFile() as unused:
            fd = unused.fileno()
            for bad in ("-1", "0", "1", "2", "invalid", "2147483648"):
                probe(fd, [OPTION + bad], b"\x02", "ignored", 0)
            for args in ([], ["plain"], [OPTION + str(fd), "extra"], ["extra", OPTION + str(fd)]):
                data = b"".join(arg.encode() + b"\0" for arg in args)
                probe(fd, args, b"\x00" + data, "ignored", 0)
        probe(202020, [OPTION + "202020"], b"\x02", "closed", 0)
    return counts
