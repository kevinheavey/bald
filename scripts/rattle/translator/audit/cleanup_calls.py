"""Observe the output guard's thread mask and cleanup through a private child."""
from contextlib import contextmanager
import os
from pathlib import Path
import re
import resource
import select
import signal
import subprocess
import tempfile

WATCHED = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGBUS)
FILES = {"current": b"one", "late": b"two", "published": b"three", "other": b"four"}
CONTROL = ("rt_sigprocmask(", "rt_sigaction(", "rt_sigreturn(", "unlink(", "unlinkat(", "tgkill(", "kill(")


def bits(signals):
    return sum(1 << (int(x) - 1) for x in signals)


def status(pid, pending, held):
    text = Path(f"/proc/{pid}/status").read_text()
    words = {k: int(v, 16) for k, v in re.findall(r"^(SigBlk|SigPnd|ShdPnd|SigCgt):\s*([0-9a-f]+)$", text, re.M)}
    watched = bits(WATCHED)
    want = bits([signal.SIGUSR2]) | (watched if held else 0)
    if (not re.search(r"^Threads:\s*1$", text, re.M)
            or words["SigBlk"] != want or words["SigCgt"] & watched != watched
            or (words["SigPnd"] | words["ShdPnd"]) & watched != (bits([pending]) if pending else 0)):
        raise ValueError(f"wrong signal state held={held} pending={pending}: {words}")


def read_exact(child, length):
    data = bytearray()
    for _ in range(length):
        if not select.select([child.stdout], [], [], 10)[0] or not (part := child.stdout.read(1)):
            raise ValueError("missing client data")
        data.extend(part)
    return bytes(data)


def receive(child, tag):
    if read_exact(child, 1) != tag:
        raise ValueError(f"missing checkpoint {tag}")


def child_pid(trace, executable):
    pid = int.from_bytes(read_exact(trace, 4), "little")
    details = Path(f"/proc/{pid}/status").read_text()
    if (not re.search(rf"^PPid:\s*{trace.pid}$", details, re.M)
            or not re.search(rf"^TracerPid:\s*{trace.pid}$", details, re.M)
            or os.getpgid(pid) != trace.pid or not Path(f"/proc/{pid}/exe").samefile(executable)):
        raise ValueError("tracee isn't the audit program")
    return pid


@contextmanager
def trace(executable, folder, inject):
    args = ["strace", "-qq", "-e", "trace=all", "-o", str(folder / "trace")]
    if inject:
        args.extend(["-e", f"inject=rt_sigprocmask:error=EIO:when={inject}"])
    mask = signal.pthread_sigmask(signal.SIG_SETMASK, [signal.SIGUSR2])
    try:
        child = subprocess.Popen([*args, executable], cwd=folder, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, bufsize=0, start_new_session=True,
                                 env=dict(os.environ, LC_ALL="C"))
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, mask)
    with child:
        try:
            pid = child_pid(child, executable)
            receive(child, b"A")
            # Bound core output even when SIGBUS is deliberately delivered.
            resource.prlimit(pid, resource.RLIMIT_CORE, (0, 0))
            fd = os.pidfd_open(pid)
            try:
                yield child, pid, fd
            finally:
                os.close(fd)
        finally:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)


def files(directory, wanted):
    actual = {f.name: f.read_bytes() for f in directory.iterdir() if f.name != "trace"}
    if actual != wanted:
        raise ValueError(f"unexpected files: {list(actual)}")


def run(executable, sig=None, at=None, inject=None):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for file, data in FILES.items():
            (folder / file).write_bytes(data)
        with trace(executable, folder, inject) as (proc, pid, fd):
            pending = None
            for tag in (b"A", b"E") if inject else (b"A", b"B", b"C", b"D"):
                if tag != b"A":
                    receive(proc, tag)
                held = tag in (b"B", b"C")
                status(pid, pending, held)
                files(folder, FILES)
                if at == tag:
                    signal.pidfd_send_signal(fd, sig)
                    if not held:
                        break
                    pending = sig
                    status(pid, pending, True)
                ack = b"F" if at == b"F" and tag == b"D" else tag
                if proc.stdin.write(ack) != 1:
                    raise ValueError("incomplete acknowledgement")
                if pending and tag == b"C":
                    break
            result = proc.wait(timeout=10)
            err = proc.stderr.read()
            if result != (-int(sig) if sig else 0) or err or proc.stdout.read():
                raise ValueError(f"unexpected termination {sig}@{at}: {result} {err[:480]}")
        wanted = dict(FILES)
        if sig and at != b"A":
            del wanted["current"], wanted["late"]
        if at == b"F":
            wanted["unbacked"] = b""
        files(folder, wanted)
        return (folder / "trace").read_text(), pid

def mask_plan(text):
    # Count all mask operations, including startup. strace numbers them
    # from one, independently for each process and syscall.
    events = [re.sub(r"\s+", " ", line) for line in text.splitlines() if line.startswith("rt_sigprocmask(")]
    target = "rt_sigprocmask(SIG_BLOCK, [HUP INT BUS TERM], "
    return [(i, call) for i, call in enumerate(events, 1) if call.startswith(target)]


def capture(text):
    """Skip runtime initialization, then check all four handlers and mask operations."""
    lines = []
    in_handler = False
    for row in text.splitlines():
        # Include *every* system call from signal delivery until death.
        in_handler |= row.startswith("--- SIG")
        if in_handler or row.startswith(CONTROL):
            lines.append(re.sub(r"\s+", " ", row))
    handler = (r"rt_sigaction\((SIG\w+), \{sa_handler=(0x[0-9a-f]+), sa_mask=\[\], "
               r"sa_flags=SA_RESTORER, sa_restorer=(0x[0-9a-f]+)\}, NULL, 8\) = 0")
    actions = [(i, found) for i, line in enumerate(lines) if (found := re.fullmatch(handler, line))
               and found[1] in {s.name for s in WATCHED}]
    if ([match[1] for _, match in actions] != [s.name for s in WATCHED]
            or len({(int(match[2], 16), int(match[3], 16)) for _, match in actions}) != 1
            or any(int(match[2], 16) < 2 or int(match[3], 16) < 2 for _, match in actions)
            or actions[3][0] != actions[0][0] + 3):
        raise ValueError("wrong cleanup action, mask, disposition or order")
    return lines[actions[-1][0]+1:], actions[-1][1][2], actions[-1][1][3]


MASKS = [
    "rt_sigprocmask(SIG_BLOCK, [HUP INT BUS TERM], [USR2], 8) = 0",
    "rt_sigprocmask(SIG_BLOCK, [HUP INT BUS TERM], [HUP INT BUS USR2 TERM], 8) = 0",
    "rt_sigprocmask(SIG_SETMASK, [HUP INT BUS USR2 TERM], NULL, 8) = 0",
    "rt_sigprocmask(SIG_SETMASK, [USR2], NULL, 8) = 0",
]


def mapped_fault(text, rattle):
    """Tie a real synchronous bus error to the page created by the test."""
    before, marker, _ = text.partition("--- SIGBUS")
    lines = before.splitlines()
    flags = "O_RDWR|O_CREAT|O_EXCL" + ("|O_NOCTTY" if rattle else "") + "|O_CLOEXEC"
    start = f'openat(AT_FDCWD, "unbacked", {flags}, 0666)'
    opened = re.fullmatch(re.escape(start) + r"\s+= (\d+)", lines[-2]) if len(lines) >= 2 else None
    if not marker or not opened:
        raise ValueError("expected a fresh file for the faulting store")
    mapping = f"mmap(NULL, 4096, PROT_READ|PROT_WRITE, MAP_SHARED, {opened[1]}, 0)"
    address = re.fullmatch(re.escape(mapping) + r"\s+= (0x[0-9a-f]+)", lines[-1])
    if not address or int(address[1], 16) == 0 or int(address[1], 16) % 4096:
        raise ValueError("unexpected mapping or page alignment")
    return f"--- SIGBUS {{si_signo=SIGBUS, si_code=BUS_ADRERR, si_addr={address[1]}}} ---"


def inspection(text, pid, sig, tag, inject=None, fault=None):
    calls, handler, restorer = capture(text)
    if inject is not None:
        # Failed syscalls print the address of the output instead of a mask.
        failed = (r"rt_sigprocmask\(SIG_BLOCK, \[HUP INT BUS TERM\], 0x[0-9a-f]+, 8\) "
                  r"= -1 EIO \(Input/output error\) \(INJECTED\)")
        if (sig or tag or len(calls) != 1 or not re.fullmatch(failed, calls[0])
                or mask_plan(text) != [(inject, calls[0])]):
            raise ValueError("expected an injected error on the first guard")
        return
    if tag != b"A":
        if calls[:4] != MASKS:
            raise ValueError(f"changed mask sequence: {calls[:4]}")
        calls = calls[4:]
    if sig is None:
        if calls:
            raise ValueError("unexpected calls after releasing both guards")
        return
    unlinks = [] if tag == b"A" else ['unlink("current") = 0', 'unlink("late") = 0']
    if len(calls) != 8 + len(unlinks) or calls[1:1+len(unlinks)] != unlinks:
        raise ValueError("unexpected handler or unlink calls")
    name = sig.name
    initial = rf"--- {name} \{{si_signo={name}, si_code=SI_USER, si_pid=\d+, si_uid=\d+\}} ---"
    if tag == b"F":
        if sig != signal.SIGBUS or not fault:
            raise ValueError("expected a synchronous bus error")
        initial = re.escape(fault)
    reset = (f"rt_sigaction({name}, {{sa_handler=SIG_DFL, sa_mask=[{name[3:]}], "
             f"sa_flags=SA_RESTORER|SA_RESTART, sa_restorer={restorer}}}, "
             f"{{sa_handler={handler}, sa_mask=[], sa_flags=SA_RESTORER, sa_restorer={restorer}}}, 8) = 0")
    raise_calls = [f"gettid() = {pid}", f"getpid() = {pid}", f"tgkill({pid}, {pid}, {name}) = 0"]
    # In the unguarded cases the signal can interrupt the pipe read.
    # The return register then belongs to that interrupted code.
    returned = "rt_sigreturn({mask=[USR2]}) = "
    if (not re.fullmatch(initial, calls[0]) or calls[-7] != reset or calls[-6:-3] != raise_calls
            or not calls[-3].startswith(returned) or (tag in (b"B", b"C") and calls[-3] != returned + "0")
            or not re.fullmatch(rf"--- {name} \{{si_signo={name}, si_code=SI_TKILL, si_pid={pid}, si_uid=\d+\}} ---",
                                calls[-2]) or calls[-1] != f"+++ killed by {name} +++"):
        raise ValueError(f"unexpected signal restoration or exit for {sig}")


def exercise(executable, rattle):
    clean, pid = run(executable)
    inspection(clean, pid, None, None)
    first, second = mask_plan(clean)
    if first[0] + 1 != second[0]:
        raise ValueError("unexpected extra signal mask change")
    error, pid = run(executable, inject=first[0])
    inspection(error, pid, None, None, first[0])
    cases = []
    for sig in WATCHED:
        for tag in (b"A", b"B", b"C", b"D"):
            observed, pid = run(executable, sig, tag)
            inspection(observed, pid, sig, tag)
            cases.append(f"{sig.name}.{tag.decode()}")
    observed, pid = run(executable, signal.SIGBUS, b"F")
    inspection(observed, pid, signal.SIGBUS, b"F", fault=mapped_fault(observed, rattle))
    return dict(signals=cases, other=["normal", "EIO", "SIGBUS.BUS_ADRERR"])
