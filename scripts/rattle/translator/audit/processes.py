"""Collect process trees from Linux linker tests, including orphaned workers."""
from contextlib import contextmanager
import ctypes
import os


@contextmanager
def subreaper():
    """Use around a single synchronous test in the standalone audit process.

    Bald may fork and return to its caller before all descendants terminate.
    A container's PID 1 may never collect them. Adopt them here, let the
    immediate child finish first, then reap descendants before the next test.
    """
    get, set_ = 37, 36  # PR_GET_CHILD_SUBREAPER, PR_SET_CHILD_SUBREAPER
    libc = ctypes.CDLL(None, use_errno=True)
    previous = ctypes.c_int()

    def control(key, value):
        if libc.prctl(key, value, 0, 0, 0) != 0:
            error = ctypes.get_errno()
            raise OSError(error, os.strerror(error))

    control(get, ctypes.byref(previous))
    control(set_, 1)
    try:
        yield
    finally:
        try:
            while True:
                try:
                    os.waitpid(-1, 0)
                except ChildProcessError:
                    break
        finally:
            control(set_, previous.value)
