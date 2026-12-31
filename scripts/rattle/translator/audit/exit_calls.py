"""Run Linux child cases for the release subprocess library."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import resource
import signal
import struct
import socket
import subprocess
import tempfile
import time

from processes import subreaper


EXPECTED = {
    "alone": 3,
    "threaded": 4,
    "success": 0,
    "fallback": 0,
    "drop": 19,
    "signal": 128 + signal.SIGKILL,
    "lock": 27,
    "realtime": -int(signal.SIGRTMAX),
}


def ignoring_children():
    # Only used in the new child, in this single-threaded audit process.
    signal.signal(signal.SIGCHLD, signal.SIG_IGN)


def checkpoint(sock, expected):
    if sock.recv(1) != expected:
        raise ValueError(f"did not reach {expected!r}")


def held(peer):
    try:
        fcntl.flock(peer, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    return False


def lock(control, probe, parent):
    checkpoint(control, b"L")
    if not held(probe):
        raise ValueError("lock lost before closing the child's copy")
    control.sendall(b"L")
    checkpoint(control, b"U")
    # The parent's close can race with the child's. Wait until the file
    # becomes lockable while the child is still holding the pipe writer.
    end = time.monotonic() + 5
    while held(probe):
        if time.monotonic() >= end:
            raise ValueError("the parent kept the lock")
        os.sched_yield()
    if parent.poll() is not None:
        raise ValueError("parent already exited before lock release")
    control.sendall(b"U")


def worker(control, parent, marker):
    credentials = struct.Struct("3i")
    data, extra, flags, _ = control.recvmsg(1, socket.CMSG_SPACE(credentials.size))
    if data != marker or len(extra) != 1 or flags:
        raise ValueError(f"missing credentials at {marker!r}")
    level, kind, raw = extra[0]
    if (level, kind) != (socket.SOL_SOCKET, socket.SCM_CREDENTIALS):
        raise ValueError("expected Linux sender credentials")
    pid, uid, gid = credentials.unpack(raw)
    if (uid, gid) != (os.getuid(), os.getgid()) or pid <= 1 or pid == parent.pid or os.getpgid(pid) != parent.pid:
        raise ValueError("unexpected notification worker")
    return pid


def success(control, parent, fallback):
    pid = worker(control, parent, b"B")
    if fallback:
        # The only process affected is our own forked child. The pipe and
        # control socket are already open. Prevent a new open of /dev/null.
        _, hard = resource.prlimit(pid, resource.RLIMIT_NOFILE)
        resource.prlimit(pid, resource.RLIMIT_NOFILE, (0, hard))
    if parent.poll() is not None:
        raise ValueError("parent exited before the notification")
    control.sendall(b"B")
    if worker(control, parent, b"A") != pid:
        raise ValueError("different child after notification")
    stdio = [Path(f"/proc/{pid}/fd/{fd}") for fd in (1, 2)]
    if fallback:
        if any(f.is_symlink() for f in stdio) or not Path(f"/proc/{pid}/fd/0").is_symlink():
            raise ValueError("fallback did not close just stdout and stderr")
    elif not all(f.samefile("/dev/null") for f in stdio):
        raise ValueError("stdio was not redirected")
    if parent.wait(timeout=10) != 0:
        raise ValueError("completion byte did not release the parent")
    control.sendall(b"A")
    checkpoint(control, b"")
    reap(parent.pid, pid)


def reap(group, pid):
    # A broken child can close the control socket before it stalls. Bound
    # this wait as well so exercise can still tear down its process group.
    deadline = time.monotonic() + 10
    while True:
        child, status = os.waitpid(-group, os.WNOHANG)
        if child:
            if child != pid or os.waitstatus_to_exitcode(status) != 3:
                raise ValueError("post-notification child exit")
            return
        if time.monotonic() >= deadline:
            raise ValueError("child did not exit after notification")
        time.sleep(0.01)


def exercise(binary, name):
    with tempfile.TemporaryDirectory() as folder, subreaper(), ExitStack() as stack:
        fds = []
        args = [str(binary.resolve(strict=True)), name]
        if name in ("success", "fallback", "lock"):
            control, client = (stack.enter_context(s) for s in socket.socketpair())
            control.settimeout(12)
            if name != "lock":
                control.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
            fds.append(client.fileno())
            args.append(str(client.fileno()))
        if name == "lock":
            path = Path(folder) / "record"
            original = stack.enter_context(path.open("xb"))
            probe = stack.enter_context(path.open("r+b"))
            path.unlink()
            fcntl.flock(original, fcntl.LOCK_EX | fcntl.LOCK_NB)
            if not held(probe):
                raise ValueError("file lock control")
            fds.append(original.fileno())
            args.append(str(original.fileno()))
        if name == "realtime":
            args.append(str(int(signal.SIGRTMAX)))
        proc = subprocess.Popen(args, cwd=folder, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                start_new_session=True, pass_fds=fds,
                                preexec_fn=None if name == "realtime" else ignoring_children)
        try:
            if fds:
                client.close()
            if name == "lock":
                original.close()
                lock(control, probe, proc)
            elif name in ("success", "fallback"):
                success(control, proc, name == "fallback")
            out, err = proc.communicate(timeout=15)
            expect = b"bald: link process killed by signal 9\n" if name == "signal" else b""
            if proc.returncode != EXPECTED[name] or out or err != expect:
                raise ValueError(f"{name} exit={proc.returncode} stdout={out!r} stderr={err!r}")
            if list(Path(folder).iterdir()):
                raise ValueError("leftover files")
            try:
                os.waitpid(-proc.pid, os.WNOHANG)
            except ChildProcessError:
                return proc.returncode
            raise ValueError("unexpected orphan")
        except BaseException:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.communicate(timeout=5)
            raise


def cases(binary):
    return {name: exercise(binary, name) for name in EXPECTED}
