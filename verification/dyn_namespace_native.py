"""Observe loaded mappings, actual relocation words and calls in a fresh glibc process."""

import ctypes as c
import json
import os
from pathlib import Path
import sys


class Info(c.Structure):
    _fields_ = [("base", c.c_size_t), ("path", c.c_char_p)]


VISIT = c.CFUNCTYPE(c.c_int, c.POINTER(Info), c.c_size_t, c.c_void_p)
PROCESS = c.CDLL(None)
PROCESS.dlopen.argtypes = [c.c_char_p, c.c_int]
PROCESS.dlopen.restype = c.c_void_p
PROCESS.dlclose.argtypes = [c.c_void_p]
PROCESS.dl_iterate_phdr.argtypes = [VISIT, c.c_void_p]
PROCESS.dlerror.restype = c.c_char_p
LOOKUP = c.CFUNCTYPE(c.c_void_p, c.c_void_p, c.c_void_p, c.c_char_p, c.c_char_p)


def lookup(images, handles, bases, mode, key, generation, symbol, version=None):
    # Call from the named mapping, including a dependency that has no
    # direct handle. A call from Python would have a different RTLD_NEXT.
    caller = LOOKUP(bases[key]+images[key]["syms"]["ns4_query"])
    handle = handles[key][-1] if mode == "handle" else (-1 if mode == "RTLD_NEXT" else None)
    func = PROCESS.dlvsym if version is not None else PROCESS.dlsym
    PROCESS.dlerror()
    result = caller(func, handle, symbol.encode(), version.encode() if version else None)
    error = PROCESS.dlerror()
    if error and (result is not None or b"undefined symbol" not in error):
        raise ValueError(error)
    return ("missing" if error else "found"), (result or 0)


def mappings(images):
    # Looking up the objects with RTLD_NOLOAD here would itself change
    # their local search lists and reference counts.
    bases = {}

    @VISIT
    def visit(info, size, data):
        name = os.path.basename(os.fsdecode(info.contents.path))
        if name in images:
            bases[name] = info.contents.base
        return 0

    PROCESS.dl_iterate_phdr(visit, None)
    return bases


def main():
    manifest = json.loads(Path(sys.argv[1]).read_text())
    images = manifest["images"]
    handles = {name: [] for name in images}
    bases = {}
    for op, name, *args in manifest["operations"]:
        result = None
        if op in ("load", "startup"):
            flags = os.RTLD_NOW if "now" in args else os.RTLD_LAZY
            if "global" in args or op == "startup":
                flags |= os.RTLD_GLOBAL
            if "no-load" in args:
                flags |= os.RTLD_NOLOAD
            if "no-delete" in args:
                flags |= os.RTLD_NODELETE
            h = PROCESS.dlopen(os.fsencode(Path(name).resolve()), flags)
            if h:
                event = "started" if op == "startup" else "opened"
                handles[name].append(h)
            else:
                event = "failed"
        elif op in ("dlsym", "dlvsym"):
            event, result = lookup(images, handles, bases, name, *args)
        elif op == "close":
            if PROCESS.dlclose(handles[name].pop()) != 0:
                raise ValueError("dlclose failed")
            event = "closed"
        elif op == "call":
            # The caller may only be a dependency. Invoke its exported
            # wrapper directly without acquiring an extra handle.
            event = "called"
            addr = bases[name] + images[name]["calls"][args[1]]
            result = c.CFUNCTYPE(c.c_int)(addr)()
        else:
            raise ValueError(op)
        bases = mappings(images)
        words = {n: {p: c.c_uint64.from_address(base+int(p)).value for p in images[n]["sites"]}
                 for n, base in bases.items()}
        print(json.dumps(dict(event=event, bases=bases, result=result, words=words)), flush=True)


if __name__ == "__main__":
    main()
