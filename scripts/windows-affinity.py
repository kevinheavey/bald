"""Run a command on a subset of this Windows host's CPUs.

    python scripts/windows-affinity.py FFFF python scripts/bench-windows-apps.py ...

The mask (hexadecimal, processor group 0) is set on this process before the
command starts, so the command and every process it starts inherit it: a
benchmark harness and each linker it runs then see a 16-CPU machine's
affinity on a larger host. Linkers size their pools from the CPUs they are
allowed (Bald does since deb729163a); `std::thread::available_parallelism`
alone counts the whole machine. Exits with the command's status.
"""

from __future__ import annotations

import ctypes
import subprocess
import sys


def main() -> int:
    if len(sys.argv) < 3:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    mask = int(sys.argv[1], 16)
    if mask == 0:
        raise SystemExit("the mask names no CPU")
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.GetCurrentProcess.restype = ctypes.c_void_p
    process = ctypes.c_void_p(kernel.GetCurrentProcess())
    if not kernel.SetProcessAffinityMask(process, ctypes.c_size_t(mask)):
        raise SystemExit(f"SetProcessAffinityMask failed: error {ctypes.get_last_error()}")
    return subprocess.run(sys.argv[2:]).returncode


if __name__ == "__main__":
    sys.exit(main())
