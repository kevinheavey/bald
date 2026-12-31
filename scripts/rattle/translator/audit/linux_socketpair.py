"""Compare the Linux channel used to launch an LTO worker, through the File handoff."""
import errno
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from linux_fd import WORKSPACE, prove
from verified import ROOT

SOURCE = Path(__file__).with_suffix(".rs")
ORIGINAL = ROOT.parents[2] / "crates/bald-lto-process/src/lib.rs"
REJECTIONS = (
    ("size", "[0u8; 8]", "[0u8; 7]", "buffer_4", "old = replicate 7 0"),
    ("kind", "0x80001", "0x80003", "may_pass", "number_1 = 1, number_2 = 524291, number_3 = 0"),
)
INJECTED = ("EINTR", "EINVAL", "ENFILE", "ENOBUFS")
CALL = "socketpair(AF_UNIX, SOCK_STREAM|SOCK_CLOEXEC, 0, "
TRANSFER = [
    CALL + "[3, 4]) = 0",
    "fcntl(3, F_GETFD) = 0x1 (flags FD_CLOEXEC)",
    "fcntl(4, F_GETFD) = 0x1 (flags FD_CLOEXEC)",
    r'write(3, "\x2a\x00\xff", 3) = 3',
    r'read(4, "\x2a\x00\xff", 3) = 3',
    r'write(4, "\x02\x11\x05", 3) = 3',
    r'read(3, "\x02\x11\x05", 3) = 3',
    "close(3) = 0",
    "fcntl(3, F_GETFD) = -1 EBADF (Bad file descriptor)",
    'read(4, "", 3) = 0',
    "close(4) = 0",
    "fcntl(4, F_GETFD) = -1 EBADF (Bad file descriptor)",
]


def control(source, original):
    # Keep the Rust comparison tied to the real channel, even if other parts of the crate change.
    start = "#[cfg(control)]\nfn channel("
    if source.count(start) != 1 or original.count("\nfn channel(") != 1:
        raise ValueError("expected one Rust control and one original channel")
    body = source[source.index(start) + len("#[cfg(control)]\n"):]
    if "\n" + body[:body.index("\n}\n") + 3] not in original:
        raise ValueError("review LTO worker channel")


def build(root):
    source = SOURCE.read_text()
    control(source, ORIGINAL.read_text())
    copy = root / SOURCE.name
    copy.write_text(source)
    subprocess.run(["rustc", "--edition=2024", "--cfg", "control", "-Dwarnings", "-O",
                    copy, "-o", root / "rust"], check=True)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="fd_pair_") as project:
        verdict = prove(Path(project), "accepted", source)
        for name, before, after, clause, witness in REJECTIONS:
            if source.count(before) != 1:
                raise ValueError(f"review {name} control")
            goal = "socketpair-status-requires-clause-" + clause
            prove(Path(project), name, source.replace(before, after), (goal, witness, "channel"))
        shutil.copy2(verdict, root / "rattle")
        if (root / "rattle").read_bytes() != verdict.read_bytes():
            raise ValueError("unexpected channel executable")
    return {k: sha256((root / k).read_bytes()).hexdigest() for k in ("rust", "rattle")}


def check_trace(trace, error):
    # Skip loader traffic. Require exactly one atomic socketpair and all subsequent channel calls.
    rows = [re.sub(r" +=", " =", line) for line in trace.splitlines()]
    starts = [i for i, line in enumerate(rows) if line.startswith("socketpair(")]
    if len(starts) != 1:
        raise ValueError("expected one socketpair")
    calls = [r for r in rows[starts[0]:] if not r.startswith("write(1, ")]
    if error is None:
        if calls != TRANSFER:
            raise ValueError(f"changed channel traffic {calls}")
    else:
        suffix = f") = -1 {error} ({os.strerror(getattr(errno, error))})"
        if error in INJECTED:
            suffix += " (INJECTED)"
        if len(calls) != 1 or not re.fullmatch(re.escape(CALL) + "0x[0-9a-f]+" + re.escape(suffix), calls[0]):
            raise ValueError(f"changed channel failure {calls}")


def inspect(root, program, error):
    # Four descriptors leave one spare. The kernel must reject the pair atomically with EMFILE.
    limit = 4 if error == "EMFILE" else 5
    extra = ["-e", f"inject=socketpair:error={error}:when=1"] if error in INJECTED else []
    log = root / f"{program}-{error}.log"
    command = ["strace", "-xx", "-qq", "-o", log, "-e", "trace=socketpair,fcntl,close,read,write",
               *extra, "prlimit", f"--nofile={limit}:{limit}", "--", root / program]
    result = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, check=True,
                            env={**os.environ, "LC_ALL": "C"}, timeout=15)
    output = f"error {getattr(errno, error)}\n".encode() if error else b"pair ok\n"
    if result.stderr or result.stdout != output:
        raise ValueError(f"{program} {error} returned {result.stdout!r} {result.stderr!r}")
    check_trace(log.read_text(), error)


def compare():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        digests = build(root)
        for error in (None, "EMFILE", *INJECTED):
            for name in digests:
                inspect(root, name, error)
        if any(sha256((root / name).read_bytes()).hexdigest() != digest for name, digest in digests.items()):
            raise ValueError("changed executable")
    return dict(sha256=digests, transfer="bidirectional, EOF, FD_CLOEXEC, closed", exhausted="EMFILE",
                injected=INJECTED, rejected=[r[0] for r in REJECTIONS])


if __name__ == "__main__":
    print(json.dumps(compare(), sort_keys=True))
