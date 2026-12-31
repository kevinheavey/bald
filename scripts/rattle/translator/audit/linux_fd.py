"""Compare the Linux calls behind the jobserver's pipe identity checks, without libc in Rattle."""
from contextlib import ExitStack
from hashlib import sha256
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from linux_std import HERE, WORKSPACE
from research import bazel
from verified import tree_hash

ERRORS = {"glibc": "-1 9 -1 9", "rattle": "-9 -9"}


BUILD = """load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(name="descriptor", crate_edition="2024", const_eval=True,
              debug_assertions=False, o3=True, proved=True, fallback=False, deps=["//library/std"])
"""
AUTO = "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n"


def check_failure(log, goal, witness, caller="main"):
    errors = [line for line in log.splitlines() if line.startswith("error:")]
    goals = [line for line in log.splitlines() if line.startswith("    goal ")]
    if (errors != [f"error: `{caller}` has goals that its tactic doesn't prove"] or len(goals) != 1
            or goal not in goals[0] or witness not in goals[0] or log.splitlines().count("found 1 error") != 1):
        raise ValueError(f"unexpected proof failure for {goal}: {log[:900]}")


def prove(root, name, source, failure=None):
    project = root / name
    (project / "src").mkdir(parents=True)
    (project / "proofs").mkdir()
    (project / "src/main.rs").write_text(source)
    (project / "proofs/Lib.antt").write_text(AUTO)
    (project / "BUILD.bazel").write_text(BUILD)
    stamp = tree_hash(project)
    output = WORKSPACE / "bazel-bin" / root.name / name / "descriptor"
    result = bazel(f"//{root.name}/{name}:descriptor", check=False)
    verdict = output.with_suffix(".verdict")
    if (stamp != tree_hash(project) or output.with_suffix(".unproved").exists()
            or output.with_suffix(".verdict.axioms").exists()):
        raise ValueError("changed inputs, fallback or additional axioms")
    if failure:
        if result.returncode != 1 or output.exists() or verdict.exists():
            raise ValueError(f"expected failed proof for {name}")
        check_failure(result.stderr, *failure)
        return
    if result.returncode:
        raise RuntimeError(result.stderr)
    if (not output.with_suffix(".theorem").stat().st_size or not verdict.stat().st_size
            or verdict.read_bytes() != output.read_bytes()):
        raise ValueError("descriptor executable differs from verdict")
    return verdict


def checked_client(target):
    # These changes still type-check. Each must fail its own Linux contract.
    source = (HERE / "linux_fd.rs").read_text()
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="linux_contract_") as tmp:
        root = Path(tmp)
        verdict = prove(root, "calls", source)
        for name, before, after, goal, witness in [
                ("size", "[0u8; 144]", "[0u8; 143]", "fstat-then-flags-ge0-requires-clause-buffer_2",
                 "old = replicate 143 0"),
                ("command", "fcntl_getfl(0, 3)", "fcntl_getfl(0, 1)", "fcntl_getfl-flags-requires-clause-may_pass",
                 "number_1 = 0, number_2 = 1")]:
            if source.count(before) != 1:
                raise ValueError(f"review {name} control")
            prove(root, name, source.replace(before, after), (goal, witness))
        shutil.copy2(verdict, target)
        if target.read_bytes() != verdict.read_bytes():
            raise ValueError("wrong executable")
    return sha256(target.read_bytes()).hexdigest()


def check_trace(text, kind, flags):
    rows = [row for row in text.splitlines() if re.match(r"(?:fstat|fcntl)\((?:0|2147483647),", row)]
    number = hex(flags) if flags else "0"
    expected = [rf"fcntl\(0, F_GETFL\)\s+= {number} \(flags [A-Z0-9_|]+\)",
                rf"fstat\(0, \{{st_mode={kind}\|[0-7]+, st_size=\d+, \.\.\.\}}\)\s+= 0",
                r"fcntl\(2147483647, F_GETFL\)\s+= -1 EBADF \(Bad file descriptor\)",
                r"fstat\(2147483647, 0x[0-9a-f]+\)\s+= -1 EBADF \(Bad file descriptor\)"]
    if len(rows) != len(expected) or not all(re.fullmatch(p, r) for p, r in zip(expected, rows)):
        raise ValueError(f"unexpected descriptor operations {rows}")


def inspect(root, fd, kind):
    stat = os.fstat(fd)
    flags = fcntl.fcntl(fd, fcntl.F_GETFL)
    record = f"{flags} {stat.st_dev} {stat.st_ino} {stat.st_mode}"
    for name, errors in ERRORS.items():
        log = root / "calls"
        proc = subprocess.run(["strace", "-qq", "-e", "trace=fcntl,fstat", "-o", log, root / name],
                              stdin=fd, check=True, capture_output=True, env=dict(os.environ, LC_ALL="C"), timeout=30)
        if (proc.stdout != f"{record}\n{errors}\n".encode() or proc.stderr
                or fcntl.fcntl(fd, fcntl.F_GETFL) != flags):
            raise ValueError(f"changed descriptor observation in {name} {proc.stdout!r} {proc.stderr[:200]!r}")
        check_trace(log.read_text(), kind, flags)


def compare():
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        root = Path(tmp)
        subprocess.run(["cc", "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", HERE / "linux_fd.c",
                        "-o", root / "glibc"], check=True)
        verdict = checked_client(root / "rattle")

        def own(fd):
            stack.callback(os.close, fd)
            return fd

        # Supply one open description as stdin to both programs. No ownership transfer or read is involved.
        file = root / "regular"
        file.write_bytes(b"input")
        inspect(root, own(os.open(file, os.O_RDONLY)), "S_IFREG")
        fifo = root / "channel"
        os.mkfifo(fifo)
        pipe = tuple(map(own, os.pipe()))
        named = (own(os.open(fifo, os.O_RDONLY | os.O_NONBLOCK)), own(os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)))
        for fd in (*pipe, *named):
            for blocking in (False, True):
                os.set_blocking(fd, blocking)
                inspect(root, fd, "S_IFIFO")
        if sha256((root / "rattle").read_bytes()).hexdigest() != verdict:
            raise ValueError("changed descriptor executable")
    return dict(regular_file=1, pipe=4, fifo=4, bad_descriptor=9, errors=ERRORS,
                caller_verdict_sha256=verdict, rejected=["size", "command"])


if __name__ == "__main__":
    print(json.dumps(compare(), sort_keys=True))
