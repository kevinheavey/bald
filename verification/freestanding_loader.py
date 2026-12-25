"""The loader for programs that call its finalizer without linking libc."""
import os
import platform
import sys


def freestanding_loader():
    """BALD_FREESTANDING_LOADER, or the loader of the system. That of glibc 2.39 stops in `_dl_fini` for such programs of any
    linker (GNU ld, LLD and Bald), so the check then ends here."""
    if path := os.environ.get("BALD_FREESTANDING_LOADER"):
        return path
    if platform.libc_ver() == ("glibc", "2.39"):
        print("Skipped: glibc 2.39 asserts in _dl_fini. Set BALD_FREESTANDING_LOADER as clanker-docs/dyn-runtime.md says.")
        sys.exit()
    return "/lib64/ld-linux-x86-64.so.2"
