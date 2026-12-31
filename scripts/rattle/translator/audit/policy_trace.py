"""Compare the actual huge-page policy operations, including unsuccessful transitions."""
import ctypes
from pathlib import Path
import re
import subprocess
import tempfile

GET = "PR_GET_THP_DISABLE"
SET = "PR_SET_THP_DISABLE"
INVALID = "-1 EINVAL (Invalid argument) (INJECTED)"
DENIED = "-1 EPERM (Operation not permitted) (INJECTED)"
PARTIAL = "3 (INJECTED)"


def expected(inherited=0, when=0, result=None):
    """A failed set leaves the real flag unchanged. Only successful lifts own a restore."""
    mode = inherited
    events = []

    def get():
        returned = result if len(events) + 1 == when else str(mode)
        events.append((GET, 0, returned))
        return returned == "1"

    def set_mode(value):
        nonlocal mode
        denied = len(events) + 1 == when
        events.append((SET, value, result if denied else "0"))
        if not denied:
            mode = value
        return not denied

    set_mode(1)
    active = get() and set_mode(0)
    # Two nested scopes end before the outer writer finishes. A failed
    # outer transition can make each inner guard responsible for restoring.
    for _ in range(2):
        if get() and set_mode(0):
            set_mode(1)
    if active:
        set_mode(1)
    # An error exits the function immediately after construction.
    if get() and set_mode(0):
        set_mode(1)
    set_mode(0)
    set_mode(1)
    set_mode(0)
    if get():
        set_mode(0)
    return events


def parse(trace):
    events = []
    for line in trace.splitlines():
        match = re.fullmatch(r"prctl\((PR_(?:GET|SET)_THP_DISABLE), ([01]), 0, 0, 0\)\s+= (.+)", line)
        if not match:
            raise ValueError(f"unrecognized policy operation {line!r}")
        op, flag, result = match.groups()
        events.append((op, int(flag), result))
    return events


def verify(trace, inherited=0, when=0, result=None):
    wanted = expected(inherited, when, result)
    actual = parse(trace)
    if actual != wanted:
        raise ValueError(f"wrong policy transitions at {when} {result}: {actual!r}, expected {wanted!r}")
    return len(actual)


def cases():
    yield 0, None, None
    for pos, (op, _, _) in enumerate(expected(), 1):
        if op == GET:
            yield pos, "error=EINVAL", INVALID
            # Mode 3 means disabled except for explicitly advised mappings.
            # A nonzero check would mistakenly try to clear this mode.
            yield pos, "retval=3", PARTIAL
        else:
            yield pos, "error=EPERM", DENIED


def check(exe):
    # Query only. All changes take place in short-lived child processes.
    inherited = ctypes.CDLL(None).prctl(42, *(ctypes.c_ulong(0) for _ in range(4)))
    if inherited not in (0, 1, 3):
        raise ValueError("cannot query the inherited Linux THP policy")
    results = {}
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name)
        for when, inject, outcome in cases():
            trace = directory / "trace"
            trace.unlink(missing_ok=True)
            cmd = ["strace", "-qq", "-e", "trace=prctl", "-o", trace]
            if inject:
                cmd.extend(["-e", f"inject=prctl:{inject}:when={when}"])
            run = subprocess.run([*cmd, exe], capture_output=True, cwd=directory, timeout=15)
            if run.returncode != 0 or run.stdout != b"guards ok\n" or run.stderr:
                raise ValueError(f"failed THP client {when} {inject}: {run}")
            key = f"{when} {inject}" if when else "normal"
            results[key] = verify(trace.read_text(), inherited, when, outcome)
    return results

