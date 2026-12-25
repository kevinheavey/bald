#!/usr/bin/env python3
"""Run Linux test commands while reaping their orphaned descendants.

A descendant that outlives the command by `BALD_TEST_ORPHAN_SECONDS` (120) is a fault: this names it, kills it and fails."""
import ctypes
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


def read(path):
    try:
        return path.read_bytes().replace(b'\0', b' ').decode(errors='replace').strip()
    except OSError:
        return ''


def descendants():
    """The processes below this one that still run, parents first."""
    children = {}
    for stat in Path('/proc').glob('[0-9]*/stat'):
        # The name, in parentheses, can contain anything.
        fields = read(stat).rpartition(')')[2].split()
        if fields and fields[0] != 'Z':
            children.setdefault(int(fields[1]), []).append(int(stat.parent.name))
    found = [os.getpid()]
    for pid in found:
        found += children.get(pid, [])
    return found[1:]


def describe(pid):
    process = Path('/proc', str(pid))
    print(f'  {pid}: {read(process/"cmdline") or read(process/"comm")}', file=sys.stderr)
    for task in sorted(process.glob('task/*')):
        state = read(task/'stat').rpartition(')')[2][:2].strip()
        print(f'    {read(task/"comm")}: {state} {read(task/"wchan")} syscall {read(task/"syscall")}', file=sys.stderr)


def run(command):
    if not command:
        raise ValueError('a test command is required')
    # Linux's subreaper adopts orphan descendants even when PID 1 is a
    # container placeholder that never waits for its children.
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    environment = dict(os.environ, BALD_TEST_SUBREAPER='1')
    child = None
    pending = []

    def forward(signum, _frame):
        if child is None:
            pending.append(signum)
            return
        try:
            os.killpg(child.pid, signum)
        except ProcessLookupError:
            pass

    for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signum, forward)
    child = subprocess.Popen(command, env=environment, start_new_session=True)
    for signum in pending:
        forward(signum, None)
    result = None
    grace = float(os.environ.get('BALD_TEST_ORPHAN_SECONDS', 120))
    deadline = None
    stuck = False
    while True:
        try:
            pid, status = os.waitpid(-1, 0 if result is None else os.WNOHANG)
        except InterruptedError:
            continue
        except ChildProcessError:
            break
        if pid == 0:
            if time.monotonic() < deadline:
                time.sleep(0.02)
                continue
            stuck = True
            # Again for what they start in the meantime.
            deadline = time.monotonic() + 1
            left = descendants()
            print(f'Still running {grace:g} s after the tests ended:', file=sys.stderr)
            for pid in left:
                describe(pid)
            for pid in left:
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            continue
        if pid == child.pid:
            child.returncode = os.waitstatus_to_exitcode(status)
            result = child.returncode
            deadline = time.monotonic() + grace
    if result is None:
        raise RuntimeError('test command exited without a wait status')
    if stuck and result == 0:
        return 1
    return result if result >= 0 else 128 - result


if __name__ == '__main__':
    sys.exit(run(sys.argv[1:]))
